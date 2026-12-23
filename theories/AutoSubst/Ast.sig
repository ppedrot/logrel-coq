sort : Type
term(tRel) : Type

tSort : sort -> term

tProd : term -> sort -> (bind term in term) -> term
tLambda : term -> sort -> (bind term in term) -> term
tApp : term -> term -> sort -> term

tNat : term
tZero : term
tSucc : term -> term
tNatElim : sort -> (bind term in term) -> term -> term -> term -> term

tEmpty : sort -> term
tEmptyElim : sort -> (bind term in term) -> term -> term

tSig : term -> (bind term in term) -> term
tPair : term -> (bind term in term) -> term -> term -> term
tFst : term -> term
tSnd : term -> term

tId : sort -> term -> term -> term -> term
tRefl : sort -> term -> term -> term
tIdElim : term -> term -> (bind term , term in term) -> term -> term -> term -> term
tTransport : term -> term -> (bind term in term) -> term -> term -> term -> term

tSquash : term -> term
tInhabits : term -> term -> term
tSquashElim : term -> (bind term in term) -> term -> term -> term

tBox : term -> term
tReturn : term -> term -> term
tBoxElim : term -> (bind term in term) -> term -> term -> term

tQuote : term -> term -> term
tInject : term -> term -> term -> term -> term
