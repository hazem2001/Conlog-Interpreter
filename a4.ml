open Conlog;;
open Printf;;

type term =
    | Primary of string
    | Relation of relation
    | List of string list

let [@warning "-8"] rec unify (t1 : term) (t2 : term) : (substitution list) option = 
    match t1, t2 with
    | Relation (atom1, args1), Relation (atom2, args2) ->
        if (atom1 = atom2) then
            match args1, args2 with
            | [], [] -> 
                Some([])
            | args1, args2 ->
                if (List.length args1 = List.length args2) then
                    unify (List args1) (List args2)
                else
                    None
        else
            None
    | Primary prim1, Primary prim2 ->
        if(isVarName(prim1)) then
            Some([(prim1, prim2)])
        else
            if(isVarName(prim2)) then
                unify (Primary prim2) (Primary prim1)
            else
                if(prim1 = prim2) then
                    Some([])
                else
                    None    
    | List list1, List list2 ->
        match list1, list2 with
        | [], [] -> Some([])
        | (first1 :: rest1), (first2 :: rest2) -> 
            match unify (Primary first1) (Primary first2) with  
            | None -> None
            | Some(sol) -> match unify (List (subArgs rest1 sol)) (List (subArgs rest2 sol)) with
                     | None -> None
                     | Some(ans) -> Some (List.rev (List.rev_append ans sol))

let [@warning "-8"] rec goThroughHorns (data: database) (hornList : database) (predList : predicate list) : substitution list option =
    match hornList with
    | [] -> None
    | horn :: restHorn ->   match freshenHornClause(horn) with
                            | (hornRelation, hornList) -> 
                                match predList with
                                | [] -> Some([]) (* Will never happen *)
                                | firstPred :: restPred -> 
                                    match firstPred with
                                    | Relation r -> 
                                        (match unify (Relation r) (Relation hornRelation) with
                                        | None -> goThroughHorns data restHorn predList
                                        | Some(sub) -> 
                                            match query data (subPredicateList (hornList @ restPred) sub) with
                                            | None -> goThroughHorns data restHorn predList
                                            | Some(sub') -> Some(sub @ sub'))
                                    | Comparison (l, op, r) -> None


and [@warning "-8"] query (data: database) (predList : predicate list) : substitution list option =
    match predList with
    | [] -> Some([])
    | firstPred :: restPred ->
        match firstPred with
        | Comparison (l, op, r) -> 
            if (op = "is") then
                match r with
                | Primary r ->  (match unify (Primary l) (Primary r) with
                                | None -> None
                                | Some(sub) -> match query data (subPredicateList restPred sub) with
                                            | None -> None
                                            | Some(sub') -> Some(sub @ sub'))       
                | Binexp _ -> match (solve r) with
                            | None -> None
                            | Some(r) -> match unify (Primary l) (Primary (string_of_int  r)) with
                                         | None -> None
                                         | Some(sub) -> match query data (subPredicateList restPred sub) with
                                                        | None -> None
                                                        | Some(sub') -> Some(sub @ sub')
            else
                if (isNum l) then
                    match solve (Primary l), op, solve r with
                        | l, ">", r -> if (l > r) then query data restPred else None
                        | l, ">=", r -> if (l >= r) then query data restPred else None
                        | l, "<", r -> if (l < r) then query data restPred else None
                        | l, "=<", r -> if (l <= r) then query data restPred else None
                        | l, "=\\=", r -> if (not (l = r)) then query data restPred else None
                        | _ -> None
                else
                    None
        | Relation r -> goThroughHorns data data predList;;
            





      
