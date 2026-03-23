type var = string
type term =
  | Var of var
  | Sym of string * term list

type formula =
  | Rel of string * term list
  | Forall of var * formula
  | Imp of formula * formula
  | Bot

let rec fv_term = function
  | Var x -> [x]
  | Sym (_, args) -> List.concat (List.map fv_term args)

let rec fv_formula = function
  | Rel (_, args) -> List.concat (List.map fv_term args)
  | Forall (x, f) -> List.filter (fun y -> y <> x) (fv_formula f)
  | Imp (f1, f2) -> fv_formula f1 @ fv_formula f2
  | Bot -> []

let fresh_var avoid prefix =
  let rec loop i =
    let name = prefix ^ string_of_int i in
    if List.mem name avoid then loop (i + 1) else name
  in loop 0

let rec subst_term (x : var) (t : term) = function
  | Var y -> if x = y then t else Var y
  | Sym (f, args) -> Sym (f, List.map (subst_term x t) args)

let rec subst_formula (x : var) (t : term) (fm : formula) : formula =
  match fm with
  | Rel (r, args) -> Rel (r, List.map (subst_term x t) args)
  | Imp (f1, f2) -> Imp (subst_formula x t f1, subst_formula x t f2)
  | Bot -> Bot
  | Forall (y, f) ->
      if x = y then Forall (y, f)
      else if not (List.mem y (fv_term t)) then
        Forall (y, subst_formula x t f)
      else
        let z = fresh_var (fv_term t @ fv_formula f @ [x]) y in
        let f_renamed = subst_formula y (Var z) f in
        Forall (z, subst_formula x t f_renamed)

let rec string_of_term = function
  | Var x -> x
  | Sym (f, []) -> f
  | Sym (f, args) -> f ^ "(" ^ String.concat "," (List.map string_of_term args) ^ ")"

let rec string_of_formula = function
  | Rel (r, args) -> r ^ "(" ^ String.concat "," (List.map string_of_term args) ^ ")"
  | Forall (x, f) -> "∀" ^ x ^ "." ^ string_of_formula f
  | Imp (f1, f2) -> "(" ^ string_of_formula f1 ^ " → " ^ string_of_formula f2 ^ ")"
  | Bot -> "⊥"
