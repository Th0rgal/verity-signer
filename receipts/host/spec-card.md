spec-card  tier=source_syntactic  ok=false  cards=77  policy=default  107.439 ms
unchecked: transitive imported axioms; semantic domain intent; FFI/environment; proof-term completeness

UNCHECKED_ASSUMPTIONS  public  LeanKey.Spec.uniform_map_on
  file  Spec/Bytes.lean
  binder  α : Type
  binder  c : Nat
  binder  l : List α
  extraction  declaration modifiers, attributes, or binders were not fully parsed
  H_1  (f : α → Bytes)
  H_2  (h : ∀ a ∈ l, (f a).length = c)
  C  Uniform c (l.map f)
  size  hypotheses=2  chars=71
  refs  syntactic_statement_refs (unelaborated)
    local  LeanKey.Spec.Uniform  := ∀ x ∈ l, x.length = c
    external  l.map
  witnesses  pos="heuristic_unverified_precondition(non_executable_domain)"  neg="heuristic_unverified_postcondition_non_trivial(∀ x ∈ (l.map f), x.length = ∀ a ∈ l, (f a).length)"

UNCHECKED_ASSUMPTIONS  public  LeanKey.Spec.flatten_uniform
  file  Spec/Bytes.lean
  binder  c : Nat
  extraction  declaration modifiers, attributes, or binders were not fully parsed
  H_1  ∀ {l : List Bytes}, Uniform c l
  C  l.flatten.length = l.length * c
  size  hypotheses=1  chars=69
  refs  syntactic_statement_refs (unelaborated)
    local  LeanKey.Spec.Uniform  := ∀ x ∈ l, x.length = c
    external  l.flatten.length, l.length
  witnesses  pos="heuristic_unverified_precondition(non_executable_domain)"  neg="heuristic_unverified_postcondition_non_trivial(l.flatten.length = l.length * c)"

UNCHECKED_ASSUMPTIONS  public  LeanKey.Spec.getD_length
  file  Spec/Bytes.lean
  binder  c : Nat
  extraction  declaration modifiers, attributes, or binders were not fully parsed
  H_1  ∀ {l : List Bytes}, Uniform c l
  H_2  ∀ {i : Nat}, i < l.length
  C  (l.getD i []).length = c
  size  hypotheses=2  chars=94
  refs  syntactic_statement_refs (unelaborated)
    local  LeanKey.Spec.Uniform  := ∀ x ∈ l, x.length = c
    external  l.getD, l.length
  witnesses  pos="heuristic_unverified_precondition(non_executable_domain)"  neg="heuristic_unverified_postcondition_non_trivial((l.getD i []).length = c)"

UNCHECKED_ASSUMPTIONS  public  LeanKey.Spec.mem_zipIdx_fst
  file  Spec/Bytes.lean
  binder  α : Type
  extraction  declaration modifiers, attributes, or binders were not fully parsed
  H_1  ∀ {l : List α} {i : Nat} {p : α × Nat}, p ∈ l.zipIdx i
  C  p.1 ∈ l
  size  hypotheses=1  chars=69
  refs  syntactic_statement_refs (unelaborated)
    external  l.zipIdx, p.1
  witnesses  pos="heuristic_unverified_precondition(non_executable_domain)"  neg="heuristic_unverified_postcondition_non_trivial(p.1 ∈ l)"

UNCHECKED_ASSUMPTIONS  public  LeanKey.Spec.getD_append_left
  file  Spec/Bytes.lean
  binder  α : Type
  extraction  declaration modifiers, attributes, or binders were not fully parsed
  H_1  ∀ (l₁ l₂ : List α) (i : Nat) (d : α), i < l₁.length
  C  (l₁ ++ l₂).getD i d = l₁.getD i d
  size  hypotheses=1  chars=96
  refs  syntactic_statement_refs (unelaborated)
    external  l₁.getD, l₁.length
  witnesses  pos="heuristic_unverified_precondition(non_executable_domain)"  neg="heuristic_unverified_postcondition_non_trivial((l₁ ++ l₂).getD i d = l₁.getD i d)"

UNCHECKED_ASSUMPTIONS  public  LeanKey.Spec.getD_append_last
  file  Spec/Bytes.lean
  binder  α : Type
  extraction  declaration modifiers, attributes, or binders were not fully parsed
  H_1  ∀ (l : List α) (a d : α) (n : Nat), n = l.length
  C  (l ++ [a]).getD n d = a
  size  hypotheses=1  chars=83
  refs  syntactic_statement_refs (unelaborated)
    external  l.length
  witnesses  pos="heuristic_unverified_precondition(non_executable_domain)"  neg="heuristic_unverified_postcondition_non_trivial((l ++ [a]).getD n d = a)"

UNCHECKED_ASSUMPTIONS  public  LeanKey.Spec.getLastD_append_singleton
  file  Spec/Bytes.lean
  binder  α : Type
  extraction  declaration modifiers, attributes, or binders were not fully parsed
  C  ∀ (l : List α) (a d : α), (l ++ [a]).getLastD d = a
  size  hypotheses=0  chars=56
  refs  syntactic_statement_refs (unelaborated)
  witnesses  pos="unconstrained_domain(no_preconditions)"  neg="heuristic_unverified_postcondition_non_trivial(∀ (l : List α) (a d : α), (l ++ [a]).getLastD d = a)"

UNCHECKED_ASSUMPTIONS  public  LeanKey.Spec.digestBytes_length
  file  Spec/Bytes.lean
  extraction  declaration modifiers, attributes, or binders were not fully parsed
  H_1  (d : Keccak.Digest256)
  C  (Keccak.digestBytes d).length = 32
  size  hypotheses=1  chars=51
  refs  syntactic_statement_refs (unelaborated)
    external  Keccak.Digest256, Keccak.digestBytes
  witnesses  pos="unconstrained_domain(no_preconditions)"  neg="heuristic_unverified_postcondition_non_trivial((Keccak.digestBytes d).length = 32)"

UNCHECKED_ASSUMPTIONS  public  LeanKey.Spec.keccak256_length
  file  Spec/Bytes.lean
  extraction  declaration modifiers, attributes, or binders were not fully parsed
  H_1  (data : Bytes)
  C  (keccak256 data).length = 32
  size  hypotheses=1  chars=34
  refs  syntactic_statement_refs (unelaborated)
  witnesses  pos="heuristic_unverified_precondition(non_executable_domain)"  neg="heuristic_unverified_postcondition_non_trivial((keccak256 data).length = 32)"

UNCHECKED_ASSUMPTIONS  public  LeanKey.Spec.be_length
  file  Spec/Bytes.lean
  binder  width x : Nat
  extraction  declaration modifiers, attributes, or binders were not fully parsed
  C  (be width x).length = width
  size  hypotheses=0  chars=31
  refs  syntactic_statement_refs (unelaborated)
  witnesses  pos="unconstrained_domain(no_preconditions)"  neg="heuristic_unverified_postcondition_non_trivial((be width x).length = width)"

UNCHECKED_ASSUMPTIONS  public  LeanKey.Spec.th_length
  file  Spec/Bytes.lean
  extraction  declaration modifiers, attributes, or binders were not fully parsed
  H_1  (P address x : Bytes)
  C  (th P address x).length = N
  size  hypotheses=1  chars=33
  refs  syntactic_statement_refs (unelaborated)
  witnesses  pos="heuristic_unverified_precondition(non_executable_domain)"  neg="heuristic_unverified_postcondition_non_trivial((th P address x).length = N)"

UNCHECKED_ASSUMPTIONS  public  LeanKey.Spec.wordBytes_length
  file  Spec/Bytes.lean
  binder  w : UInt64
  extraction  declaration modifiers, attributes, or binders were not fully parsed
  C  (Keccak.wordBytes w).length = 8
  size  hypotheses=0  chars=38
  refs  syntactic_statement_refs (unelaborated)
    external  Keccak.wordBytes
  witnesses  pos="unconstrained_domain(no_preconditions)"  neg="heuristic_unverified_postcondition_non_trivial((Keccak.wordBytes w).length = 8)"

UNCHECKED_ASSUMPTIONS  public  LeanKey.Spec.rateBytes_length
  file  Spec/Bytes.lean
  extraction  declaration modifiers, attributes, or binders were not fully parsed
  H_1  (state : Keccak.KeccakState)
  C  (Keccak.rateBytes state).length = 136
  size  hypotheses=1  chars=56
  refs  syntactic_statement_refs (unelaborated)
    external  Keccak.KeccakState, Keccak.rateBytes
  witnesses  pos="unconstrained_domain(no_preconditions)"  neg="heuristic_unverified_postcondition_non_trivial((Keccak.rateBytes state).length = 136)"

UNCHECKED_ASSUMPTIONS  public  LeanKey.Spec.squeeze_uniform
  file  Spec/Bytes.lean
  binder  k : Nat
  extraction  declaration modifiers, attributes, or binders were not fully parsed
  H_1  (state : Keccak.KeccakState)
  C  (Keccak.squeeze k state).length = k + 1 ∧ Uniform 136 (Keccak.squeeze k state)
  size  hypotheses=1  chars=101
  refs  syntactic_statement_refs (unelaborated)
    local  LeanKey.Spec.Uniform  := ∀ x ∈ l, x.length = c
    external  Keccak.KeccakState, Keccak.squeeze
  witnesses  pos="unconstrained_domain(no_preconditions)"  neg="heuristic_unverified_postcondition_non_trivial((Keccak.squeeze k state).length = k + 1 ∧ ∀ x ∈ (Keccak.squeeze k sta...

UNCHECKED_ASSUMPTIONS  public  LeanKey.Spec.shake256_length
  file  Spec/Bytes.lean
  binder  n : Nat
  extraction  declaration modifiers, attributes, or binders were not fully parsed
  H_1  (data : Bytes)
  C  (shake256 data n).length = n
  size  hypotheses=1  chars=38
  refs  syntactic_statement_refs (unelaborated)
  witnesses  pos="heuristic_unverified_precondition(non_executable_domain)"  neg="heuristic_unverified_postcondition_non_trivial((shake256 data n).length = n)"

UNCHECKED_ASSUMPTIONS  public  LeanKey.Spec.be_succ
  file  Spec/Bytes.lean
  binder  w x : Nat
  extraction  declaration modifiers, attributes, or binders were not fully parsed
  C  be (w + 1) x = (x / 256 ^ w).toUInt8 :: be w x
  size  hypotheses=0  chars=50
  refs  syntactic_statement_refs (unelaborated)
  witnesses  pos="unconstrained_domain(no_preconditions)"  neg="heuristic_unverified_postcondition_non_trivial(be (w + 1) x = (x / 256 ^ w).toUInt8 :: be w x)"

UNCHECKED_ASSUMPTIONS  public  LeanKey.Spec.toNat_be
  file  Spec/Bytes.lean
  binder  w x : Nat
  extraction  declaration modifiers, attributes, or binders were not fully parsed
  C  toNat (be w x) = x % 256 ^ w
  size  hypotheses=0  chars=32
  refs  syntactic_statement_refs (unelaborated)
  witnesses  pos="unconstrained_domain(no_preconditions)"  neg="heuristic_unverified_postcondition_non_trivial(toNat (be w x) = x % 256 ^ w)"

UNCHECKED_ASSUMPTIONS  public  LeanKey.Spec.be_injective
  file  Spec/Bytes.lean
  binder  w x y : Nat
  extraction  declaration modifiers, attributes, or binders were not fully parsed
  H_1  (hx : x < 256 ^ w)
  H_2  (hy : y < 256 ^ w)
  H_3  (h : be w x = be w y)
  C  x = y
  size  hypotheses=3  chars=49
  refs  syntactic_statement_refs (unelaborated)
  witnesses  pos="heuristic_unverified_precondition(non_executable_domain)"  neg="eval_refuted_postcondition(violations=204/256; w=0x0000000000000001, x=0x0000000000000000, y=0x00000000ffffffff)"

UNCHECKED_ASSUMPTIONS  public  LeanKey.Spec.adrs_length
  file  Spec/Bytes.lean
  binder  l t ty kp w2 w3 : Nat
  extraction  declaration modifiers, attributes, or binders were not fully parsed
  C  (adrs l t ty kp w2 w3).length = 22
  size  hypotheses=0  chars=38
  refs  syntactic_statement_refs (unelaborated)
  witnesses  pos="unconstrained_domain(no_preconditions)"  neg="heuristic_unverified_postcondition_non_trivial((adrs l t ty kp w2 w3).length = 22)"

UNCHECKED_ASSUMPTIONS  public  LeanKey.Spec.adrs_injective
  file  Spec/Bytes.lean
  binder  l₁ t₁ y₁ k₁ a₁ b₁ l₂ t₂ y₂ k₂ a₂ b₂ : Nat
  extraction  declaration modifiers, attributes, or binders were not fully parsed
  H_1  (hl₁ : l₁ < 256)
  H_2  (hl₂ : l₂ < 256)
  H_3  (ht₁ : t₁ < 256 ^ 8)
  H_4  (ht₂ : t₂ < 256 ^ 8)
  H_5  (hy₁ : y₁ < 256)
  H_6  (hy₂ : y₂ < 256)
  H_7  (hk₁ : k₁ < 256 ^ 4)
  H_8  (hk₂ : k₂ < 256 ^ 4)
  H_9  (ha₁ : a₁ < 256 ^ 4)
  H_10  (ha₂ : a₂ < 256 ^ 4)
  H_11  (hb₁ : b₁ < 256 ^ 4)
  H_12  (hb₂ : b₂ < 256 ^ 4)
  H_13  (h : adrs l₁ t₁ y₁ k₁ a₁ b₁ = adrs l₂ t₂ y₂ k₂ a₂ b₂)
  C  l₁ = l₂ ∧ t₁ = t₂ ∧ y₁ = y₂ ∧ k₁ = k₂ ∧ a₁ = a₂ ∧ b₁ = b₂
  size  hypotheses=13  chars=249
  refs  syntactic_statement_refs (unelaborated)
  witnesses  pos="heuristic_unverified_precondition(non_executable_domain)"  neg="heuristic_unverified_postcondition_non_trivial(l₁ = l₂ ∧ t₁ = t₂ ∧ y₁ = y₂ ∧ k₁ = k₂ ∧ a₁ = a₂ ∧ b₁ = b₂)"

UNCHECKED_ASSUMPTIONS  public  LeanKey.Spec.take_left_be
  file  Spec/Bytes.lean
  binder  w x : Nat
  extraction  declaration modifiers, attributes, or binders were not fully parsed
  H_1  (rest : Bytes)
  C  (be w x ++ rest).take w = be w x
  size  hypotheses=1  chars=42
  refs  syntactic_statement_refs (unelaborated)
  witnesses  pos="heuristic_unverified_precondition(non_executable_domain)"  neg="heuristic_unverified_postcondition_non_trivial((be w x ++ rest).take w = be w x)"

UNCHECKED_ASSUMPTIONS  public  LeanKey.Spec.append_cancel_suffix
  file  Spec/Bytes.lean
  binder  α : Type
  binder  b₁ b₂ c : List α
  extraction  declaration modifiers, attributes, or binders were not fully parsed
  H_1  (h : b₁ ++ c = b₂ ++ c)
  C  b₁ = b₂
  size  hypotheses=1  chars=37
  refs  syntactic_statement_refs (unelaborated)
  witnesses  pos="heuristic_unverified_precondition(non_executable_domain)"  neg="heuristic_unverified_postcondition_non_trivial(b₁ = b₂)"

UNCHECKED_ASSUMPTIONS  public  LeanKey.Spec.append_inj_mid
  file  Spec/Bytes.lean
  binder  α : Type
  binder  a b₁ b₂ c : List α
  extraction  declaration modifiers, attributes, or binders were not fully parsed
  H_1  (h : a ++ b₁ ++ c = a ++ b₂ ++ c)
  C  b₁ = b₂
  size  hypotheses=1  chars=47
  refs  syntactic_statement_refs (unelaborated)
  witnesses  pos="heuristic_unverified_precondition(non_executable_domain)"  neg="heuristic_unverified_postcondition_non_trivial(b₁ = b₂)"

UNCHECKED_ASSUMPTIONS  public  LeanKey.Spec.chunks_length
  file  Spec/Bytes.lean
  binder  size : Nat
  extraction  declaration modifiers, attributes, or binders were not fully parsed
  H_1  (x : Bytes)
  H_2  (hs : size ≠ 0)
  C  (chunks x size).length = (x.length + size - 1) / size
  size  hypotheses=2  chars=72
  refs  syntactic_statement_refs (unelaborated)
    external  x.length
  witnesses  pos="heuristic_unverified_precondition(non_executable_domain)"  neg="heuristic_unverified_postcondition_non_trivial((chunks x size).length = (x.length + size - 1) / size)"

UNCHECKED_ASSUMPTIONS  public  LeanKey.Spec.mem_chunks
  file  Spec/Bytes.lean
  binder  size : Nat
  extraction  declaration modifiers, attributes, or binders were not fully parsed
  H_1  (x c : Bytes)
  H_2  (hs : size ≠ 0)
  H_3  (h : c ∈ chunks x size)
  C  ∃ i < (x.length + size - 1) / size, (x.drop (i * size)).take size = c
  size  hypotheses=3  chars=106
  refs  syntactic_statement_refs (unelaborated)
    external  x.drop, x.length
  witnesses  pos="heuristic_unverified_precondition(non_executable_domain)"  neg="heuristic_unverified_postcondition_non_trivial(∃ i < (x.length + size - 1) / size, (x.drop (i * size)).take size = c)"

UNCHECKED_ASSUMPTIONS  public  LeanKey.Spec.chunks_uniform
  file  Spec/Bytes.lean
  binder  count : Nat
  extraction  declaration modifiers, attributes, or binders were not fully parsed
  H_1  (x : Bytes)
  H_2  (hx : x.length = count * N)
  C  Uniform N (chunks x N)
  size  hypotheses=2  chars=53
  refs  syntactic_statement_refs (unelaborated)
    local  LeanKey.Spec.Uniform  := ∀ x ∈ l, x.length = c
    external  x.length
  witnesses  pos="heuristic_unverified_precondition(non_executable_domain)"  neg="heuristic_unverified_postcondition_non_trivial(∀ x ∈ (chunks x N), x.length = N)"

UNCHECKED_ASSUMPTIONS  public  LeanKey.Spec.secrets_uniform
  file  Spec/Bytes.lean
  binder  count : Nat
  extraction  declaration modifiers, attributes, or binders were not fully parsed
  H_1  (P S : Bytes)
  H_2  (address : Bytes)
  C  Uniform N (secrets P S count address) ∧ (secrets P S count address).length = count
  size  hypotheses=2  chars=98
  refs  syntactic_statement_refs (unelaborated)
    local  LeanKey.Spec.Uniform  := ∀ x ∈ l, x.length = c
  witnesses  pos="heuristic_unverified_precondition(non_executable_domain)"  neg="heuristic_unverified_postcondition_non_trivial(∀ x ∈ (secrets P S count address), x.length = N ∧ (secrets P S count ...

UNCHECKED_ASSUMPTIONS  public  LeanKey.Spec.chain_length
  file  Spec/Bytes.lean
  binder  layer tree leaf i : Nat
  binder  start stop : Nat
  extraction  declaration modifiers, attributes, or binders were not fully parsed
  H_1  (P : Bytes)
  H_2  (value : Bytes)
  H_3  (hv : value.length = N)
  C  (chain P layer tree leaf i value start stop).length = N
  size  hypotheses=3  chars=92
  refs  syntactic_statement_refs (unelaborated)
    external  value.length
  witnesses  pos="heuristic_unverified_precondition(non_executable_domain)"  neg="heuristic_unverified_postcondition_non_trivial((chain P layer tree leaf i value start stop).length = value.length)"

UNCHECKED_ASSUMPTIONS  public  LeanKey.Spec.wotsSign_length
  file  Spec/Bytes.lean
  binder  layer tree leaf : Nat
  extraction  declaration modifiers, attributes, or binders were not fully parsed
  H_1  (P S : Bytes)
  H_2  (M sig : Bytes)
  H_3  (h : wotsSign P S layer tree leaf M = some sig)
  C  sig.length = 4 + V * N
  size  hypotheses=3  chars=80
  refs  syntactic_statement_refs (unelaborated)
    external  sig.length
  witnesses  pos="heuristic_unverified_precondition(non_executable_domain)"  neg="heuristic_unverified_postcondition_non_trivial(sig.length = 4 + V * N)"

UNCHECKED_ASSUMPTIONS  public  LeanKey.Spec.merkle_levels
  file  Spec/Bytes.lean
  extraction  declaration modifiers, attributes, or binders were not fully parsed
  H_1  (node : Nat → Nat → Bytes → Bytes)
  C  ∀ (h : Nat) (leaves : List Bytes), (merkle node h leaves).length = h + 1
  size  hypotheses=1  chars=98
  refs  syntactic_statement_refs (unelaborated)
  witnesses  pos="unconstrained_domain(no_preconditions)"  neg="heuristic_unverified_postcondition_non_trivial(∀ (h : Nat) (leaves : List Bytes), (merkle node h leaves).length = h ...

UNCHECKED_ASSUMPTIONS  public  LeanKey.Spec.merkle_last
  file  Spec/Bytes.lean
  extraction  declaration modifiers, attributes, or binders were not fully parsed
  H_1  (node : Nat → Nat → Bytes → Bytes)
  H_2  (hnode : ∀ z i x, (node z i x).length = N)
  H_3  ∀ (h : Nat) (leaves : List Bytes), Uniform N leaves
  C  ((merkle node h leaves).getLastD []).length = leaves.length / 2 ^ h ∧
        Uniform N ((merkle node h leaves).getLastD [])
  size  hypotheses=3  chars=243
  refs  syntactic_statement_refs (unelaborated)
    local  LeanKey.Spec.Uniform  := ∀ x ∈ l, x.length = c
    external  leaves.length
  witnesses  pos="heuristic_unverified_precondition(non_executable_domain)"  neg="heuristic_unverified_postcondition_non_trivial(((merkle node h leaves).getLastD []).length = leaves.length / 2 ^ h ∧...

UNCHECKED_ASSUMPTIONS  public  LeanKey.Spec.merkle_level
  file  Spec/Bytes.lean
  extraction  declaration modifiers, attributes, or binders were not fully parsed
  H_1  (node : Nat → Nat → Bytes → Bytes)
  H_2  (hnode : ∀ z i x, (node z i x).length = N)
  H_3  ∀ (h : Nat) (leaves : List Bytes), Uniform N leaves
  C  ∀ z ≤ h,
      ((merkle node h leaves).getD z []).length = leaves.length / 2 ^ z ∧
        Uniform N ((merkle node h leaves).getD z [])
  size  hypotheses=3  chars=248
  refs  syntactic_statement_refs (unelaborated)
    local  LeanKey.Spec.Uniform  := ∀ x ∈ l, x.length = c
    external  leaves.length
  witnesses  pos="heuristic_unverified_precondition(non_executable_domain)"  neg="heuristic_unverified_postcondition_non_trivial(∀ z ≤ h,\n      ((merkle node h leaves).getD z []).length = leaves.le...

UNCHECKED_ASSUMPTIONS  public  LeanKey.Spec.frames_admissible
  file  Spec/Emission.lean
  extraction  declaration modifiers, attributes, or binders were not fully parsed
  extraction  file-local instances, notation, or shadowed standard names leave instance binders unverified
  H_1  (d : Device)
  H_2  (r : Reply)
  H_3  (h : ReplyWellFormed r)
  C  ∀ f ∈ framesOf d r, Admissible d.pk f
  size  hypotheses=3  chars=68
  refs  syntactic_statement_refs (unelaborated)
    external  d.pk
  witnesses  pos="heuristic_unverified_precondition(non_executable_domain)"  neg="heuristic_unverified_postcondition_non_trivial(∀ f ∈ framesOf d r, Admissible d.pk f)"

UNCHECKED_ASSUMPTIONS  public  LeanKey.Spec.emit_nonInterference
  file  Spec/Emission.lean
  extraction  declaration modifiers, attributes, or binders were not fully parsed
  extraction  file-local instances, notation, or shadowed standard names leave instance binders unverified
  H_1  (d₁ d₂ : Device)
  H_2  (r : Reply)
  H_3  (h : d₁.pk = d₂.pk)
  C  emit d₁ r = emit d₂ r
  size  hypotheses=3  chars=48
  refs  syntactic_statement_refs (unelaborated)
    local  LeanKey.Spec.emit  := framesOf d r
    external  d₁.pk, d₂.pk
  witnesses  pos="heuristic_unverified_precondition(non_executable_domain)"  neg="heuristic_unverified_postcondition_non_trivial(framesOf d₁ r = framesOf d₂ r)"

UNCHECKED_ASSUMPTIONS  public  LeanKey.Spec.deviceStep_wipes
  file  Spec/Emission.lean
  extraction  declaration modifiers, attributes, or binders were not fully parsed
  extraction  file-local instances, notation, or shadowed standard names leave instance binders unverified
  H_1  (d : Device)
  H_2  (r : Reply)
  C  (deviceStep d r).1.scratch = [] ∧ (deviceStep d r).2 = emit d r
  size  hypotheses=2  chars=76
  refs  syntactic_statement_refs (unelaborated)
    local  LeanKey.Spec.emit  := framesOf d r
    local  LeanKey.Spec.deviceStep  := ({ d with scratch := [] }, emit d r)
  witnesses  pos="heuristic_unverified_precondition(non_executable_domain)"  neg="heuristic_unverified_postcondition_non_trivial((deviceStep d r).1.scratch = [] ∧ (deviceStep d r).2 = framesOf d r)"

UNCHECKED_ASSUMPTIONS  public  LeanKey.Spec.emission_spec
  file  Spec/Emission.lean
  extraction  declaration modifiers, attributes, or binders were not fully parsed
  extraction  file-local instances, notation, or shadowed standard names leave instance binders unverified
  C  EmissionSpec emit deviceStep
  size  hypotheses=0  chars=28
  refs  syntactic_statement_refs (unelaborated)
    local  LeanKey.Spec.emit  := framesOf d r
    local  LeanKey.Spec.deviceStep  := ({ d with scratch := [] }, emit d r)
    local  LeanKey.Spec.EmissionSpec  := (∀ d r, ReplyWellFormed r → ∀ f ∈ emit d r, Admissible d.pk f) ∧ (∀ d₁ d₂ r, d₁.pk = d₂.pk → emi…
  witnesses  pos="unconstrained_domain(no_preconditions)"  neg="heuristic_unverified_postcondition_non_trivial(∀ d r, ReplyWellFormed r → ∀ f ∈ emit d r, Admissible d.pk f ∧ ∀ d₁ d...

UNCHECKED_ASSUMPTIONS  public  LeanKey.Spec.result_wellFormed
  file  Spec/Emission.lean
  extraction  declaration modifiers, attributes, or binders were not fully parsed
  extraction  file-local instances, notation, or shadowed standard names leave instance binders unverified
  H_1  (sk : SecretKey)
  H_2  (hw : KeyWellFormed sk)
  H_3  (hb : sk.b ≤ 18)
  H_4  (w : Wallet)
  H_5  (req : Request)
  H_6  (hlim : w.budget ≤ w.profile.limit)
  C  ReplyWellFormed (.result (walletStep w req (fun _ m => sign sk m)).2)
  size  hypotheses=6  chars=148
  refs  syntactic_statement_refs (unelaborated)
    external  sk.b, w.budget, w.profile.limit
  witnesses  pos="heuristic_unverified_precondition(non_executable_domain)"  neg="heuristic_unverified_postcondition_non_trivial(ReplyWellFormed (.result (walletStep w req (fun _ m => sign sk m)).2))"

UNCHECKED_ASSUMPTIONS  public  LeanKey.Spec.result_frames_admissible
  file  Spec/Emission.lean
  extraction  declaration modifiers, attributes, or binders were not fully parsed
  extraction  file-local instances, notation, or shadowed standard names leave instance binders unverified
  H_1  (d : Device)
  H_2  (sk : SecretKey)
  H_3  (hw : KeyWellFormed sk)
  H_4  (hb : sk.b ≤ 18)
  H_5  (w : Wallet)
  H_6  (req : Request)
  H_7  (hlim : w.budget ≤ w.profile.limit)
  C  ∀ f ∈ emit d (.result (walletStep w req (fun _ m => sign sk m)).2), Admissible d.pk f
  size  hypotheses=7  chars=171
  refs  syntactic_statement_refs (unelaborated)
    local  LeanKey.Spec.emit  := framesOf d r
    external  d.pk, sk.b, w.budget, w.profile.limit
  witnesses  pos="heuristic_unverified_precondition(non_executable_domain)"  neg="heuristic_unverified_postcondition_non_trivial(∀ f ∈ emit d (.result (walletStep w req (fun _ m => sign sk m)).2), A...

UNCHECKED_ASSUMPTIONS  public  LeanKey.Spec.wotsPk_length
  file  Spec/Signer.lean
  binder  layer tree leaf : Nat
  extraction  declaration modifiers, attributes, or binders were not fully parsed
  H_1  (P S : Bytes)
  C  (wotsPk P S layer tree leaf).length = N
  size  hypotheses=1  chars=49
  refs  syntactic_statement_refs (unelaborated)
  witnesses  pos="heuristic_unverified_precondition(non_executable_domain)"  neg="heuristic_unverified_postcondition_non_trivial((wotsPk P S layer tree leaf).length = N)"

UNCHECKED_ASSUMPTIONS  public  LeanKey.Spec.path_length
  file  Spec/Signer.lean
  binder  h : Nat
  binder  leaves : List Bytes
  binder  leaf : Nat
  extraction  declaration modifiers, attributes, or binders were not fully parsed
  H_1  (node : Nat → Nat → Bytes → Bytes)
  H_2  (hnode : ∀ z i x, (node z i x).length = N)
  H_3  (hl : Uniform N leaves)
  H_4  (hlen : leaves.length = 2 ^ h)
  H_5  (hleaf : leaf < 2 ^ h)
  C  ((List.range h).map fun z =>
      ((merkle node h leaves).getD z []).getD ((leaf / 2 ^ z).xor 1) []).flatten.length = h * N
  size  hypotheses=5  chars=254
  refs  syntactic_statement_refs (unelaborated)
    external  List.range, flatten.length, leaves.length
  witnesses  pos="heuristic_unverified_precondition(non_executable_domain)"  neg="heuristic_unverified_postcondition_non_trivial(((List.range h).map fun z =>\n      ((merkle node h leaves).getD z []...

UNCHECKED_ASSUMPTIONS  public  LeanKey.Spec.forsSign_eq
  file  Spec/Signer.lean
  binder  tree leaf : Nat
  binder  indices : List Nat
  extraction  declaration modifiers, attributes, or binders were not fully parsed
  H_1  (P S : Bytes)
  C  (forsSign P S tree leaf indices).2 =
      (indices.zipIdx.foldl (forsStep P S tree leaf) ([], [])).2
  size  hypotheses=1  chars=120
  refs  syntactic_statement_refs (unelaborated)
    local  LeanKey.Spec.forsStep  := let roots := acc.1 let sig := acc.2 let s := sc.1 let c := sc.2 let node := forsNode P tree leaf…
    external  indices.zipIdx.foldl
  witnesses  pos="heuristic_unverified_precondition(non_executable_domain)"  neg="heuristic_unverified_postcondition_non_trivial((forsSign P S tree leaf indices).2 = (indices.zipIdx.foldl (forsStep ...

UNCHECKED_ASSUMPTIONS  public  LeanKey.Spec.forsStep_snd
  file  Spec/Signer.lean
  binder  tree leaf : Nat
  binder  sc : Nat × Nat
  extraction  declaration modifiers, attributes, or binders were not fully parsed
  H_1  (P S : Bytes)
  H_2  (acc : Bytes × Bytes)
  C  (forsStep P S tree leaf acc sc).2 =
      acc.2 ++ (secrets P S (2 ^ A) (adrs 0 tree FORS_PRF leaf 0 (sc.2 * 2 ^ A))).getD sc.1 [] ++
        ((List.range A).map fun z =>
          ((merkle (forsNode P tree leaf sc.2) A
            ((secrets P S (2 ^ A) (adrs 0 tree FORS_PRF leaf 0 (sc.2 * 2 ^ A))).zipIdx.map
              fun (x, j) => forsNode P tree leaf sc.2 0 j x)).getD z []).getD
            ((sc.1 / 2 ^ z).xor 1) []).flatten
  size  hypotheses=2  chars=469
  refs  syntactic_statement_refs (unelaborated)
    local  LeanKey.Spec.forsStep  := let roots := acc.1 let sig := acc.2 let s := sc.1 let c := sc.2 let node := forsNode P tree leaf…
    external  List.range, acc.2, sc.1, sc.2, zipIdx.map
  witnesses  pos="heuristic_unverified_precondition(non_executable_domain)"  neg="heuristic_unverified_postcondition_non_trivial((forsStep P S tree leaf acc sc).2 = acc.2 ++ (secrets P S (2 ^ A) (ad...

UNCHECKED_ASSUMPTIONS  public  LeanKey.Spec.forsStep_length
  file  Spec/Signer.lean
  binder  tree leaf : Nat
  binder  sc : Nat × Nat
  binder  n : Nat
  extraction  declaration modifiers, attributes, or binders were not fully parsed
  H_1  (P S : Bytes)
  H_2  (acc : Bytes × Bytes)
  H_3  (hacc : acc.2.length = n * ((1 + A) * N))
  H_4  (hs : sc.1 < 2 ^ A)
  C  (forsStep P S tree leaf acc sc).2.length = (n + 1) * ((1 + A) * N)
  size  hypotheses=4  chars=150
  refs  syntactic_statement_refs (unelaborated)
    local  LeanKey.Spec.forsStep  := let roots := acc.1 let sig := acc.2 let s := sc.1 let c := sc.2 let node := forsNode P tree leaf…
    external  acc.2.length, sc.1
  witnesses  pos="heuristic_unverified_precondition(non_executable_domain)"  neg="heuristic_unverified_postcondition_non_trivial((forsStep P S tree leaf acc sc).2.length = (n + 1) * ((1 + A) * N))"

UNCHECKED_ASSUMPTIONS  public  LeanKey.Spec.fors_foldl_length
  file  Spec/Signer.lean
  binder  tree leaf : Nat
  extraction  declaration modifiers, attributes, or binders were not fully parsed
  H_1  (P S : Bytes)
  H_2  ∀ (l : List (Nat × Nat)) (acc : Bytes × Bytes) (n : Nat), acc.2.length = n * ((1 + A) * N)
  H_3  (∀ p ∈ l, p.1 < 2 ^ A)
  C  (l.foldl (forsStep P S tree leaf) acc).2.length = (n + l.length) * ((1 + A) * N)
  size  hypotheses=3  chars=220
  refs  syntactic_statement_refs (unelaborated)
    local  LeanKey.Spec.forsStep  := let roots := acc.1 let sig := acc.2 let s := sc.1 let c := sc.2 let node := forsNode P tree leaf…
    external  acc.2.length, l.foldl, l.length, p.1
  witnesses  pos="heuristic_unverified_precondition(non_executable_domain)"  neg="heuristic_unverified_postcondition_non_trivial((l.foldl (forsStep P S tree leaf) acc).2.length = (n + l.length) * ((...

UNCHECKED_ASSUMPTIONS  public  LeanKey.Spec.forsSign_sig_length
  file  Spec/Signer.lean
  binder  tree leaf : Nat
  binder  indices : List Nat
  extraction  declaration modifiers, attributes, or binders were not fully parsed
  H_1  (P S : Bytes)
  H_2  (hb : ∀ s ∈ indices, s < 2 ^ A)
  C  (forsSign P S tree leaf indices).2.length = indices.length * ((1 + A) * N)
  size  hypotheses=2  chars=118
  refs  syntactic_statement_refs (unelaborated)
    external  indices.length
  witnesses  pos="heuristic_unverified_precondition(non_executable_domain)"  neg="heuristic_unverified_postcondition_non_trivial((forsSign P S tree leaf indices).2.length = indices.length * ((1 + A)...

UNCHECKED_ASSUMPTIONS  public  LeanKey.Spec.signLayer_lower_length
  file  Spec/Signer.lean
  binder  index layer : Nat
  extraction  declaration modifiers, attributes, or binders were not fully parsed
  H_1  (sk : SecretKey)
  H_2  (M sig root : Bytes)
  H_3  (hl : layer < 2)
  H_4  (h : signLayer sk index layer M = some (sig, root))
  C  sig.length = 4 + V * N + LAYERS.getD layer 0 * N
  size  hypotheses=4  chars=124
  refs  syntactic_statement_refs (unelaborated)
    external  LAYERS.getD, sig.length
  witnesses  pos="heuristic_unverified_precondition(non_executable_domain)"  neg="heuristic_unverified_postcondition_non_trivial(sig.length = 4 + V * N + LAYERS.getD layer 0 * N)"

UNCHECKED_ASSUMPTIONS  public  LeanKey.Spec.keygen_wellFormed
  file  Spec/Signer.lean
  binder  b : Nat
  extraction  declaration modifiers, attributes, or binders were not fully parsed
  H_1  (S : Bytes)
  C  KeyWellFormed (keygen S b).2
  size  hypotheses=1  chars=38
  refs  syntactic_statement_refs (unelaborated)
  witnesses  pos="heuristic_unverified_precondition(non_executable_domain)"  neg="heuristic_unverified_postcondition_non_trivial(KeyWellFormed (keygen S b).2)"

UNCHECKED_ASSUMPTIONS  public  LeanKey.Spec.signLayer_top_length
  file  Spec/Signer.lean
  binder  index : Nat
  extraction  declaration modifiers, attributes, or binders were not fully parsed
  H_1  (sk : SecretKey)
  H_2  (hw : KeyWellFormed sk)
  H_3  (hb : sk.b ≤ 18)
  H_4  (M sig root : Bytes)
  H_5  (hleaf : (position index 2).2 < 2 ^ sk.b)
  H_6  (h : signLayer sk index 2 M = some (sig, root))
  C  sig.length = 4 + V * N + 18 * N
  size  hypotheses=6  chars=152
  refs  syntactic_statement_refs (unelaborated)
    external  sig.length, sk.b
  witnesses  pos="heuristic_unverified_precondition(non_executable_domain)"  neg="heuristic_unverified_postcondition_non_trivial(sig.length = 4 + V * N + 18 * N)"

UNCHECKED_ASSUMPTIONS  public  LeanKey.Spec.digest_indices
  file  Spec/Signer.lean
  extraction  declaration modifiers, attributes, or binders were not fully parsed
  H_1  (R P root m : Bytes)
  C  (digest R P root m).2.length = K ∧ ∀ s ∈ (digest R P root m).2, s < 2 ^ A
  size  hypotheses=1  chars=79
  refs  syntactic_statement_refs (unelaborated)
  witnesses  pos="heuristic_unverified_precondition(non_executable_domain)"  neg="heuristic_unverified_postcondition_non_trivial((digest R P root m).2.length = K ∧ ∀ s ∈ (digest R P root m).2, s < 2...

UNCHECKED_ASSUMPTIONS  public  LeanKey.Spec.randomizer_ok
  file  Spec/Signer.lean
  extraction  declaration modifiers, attributes, or binders were not fully parsed
  H_1  (sk : SecretKey)
  H_2  (m : Bytes)
  H_3  ∀ (attempts r : Nat) {R : Bytes} {index : Nat} {indices : List Nat},
      randomizer sk m attempts r = some (R, index, indices)
  C  R.length = N ∧ (position index 2).2 < 2 ^ sk.b ∧ indices.length = K ∧
        ∀ s ∈ indices, s < 2 ^ A
  size  hypotheses=3  chars=255
  refs  syntactic_statement_refs (unelaborated)
    external  R.length, indices.length, sk.b
  witnesses  pos="heuristic_unverified_precondition(non_executable_domain)"  neg="heuristic_unverified_postcondition_non_trivial(R.length = N ∧ (position index 2).2 < 2 ^ sk.b ∧ indices.length = K ∧...

UNCHECKED_ASSUMPTIONS  public  LeanKey.Spec.sign_length
  file  Spec/Signer.lean
  extraction  declaration modifiers, attributes, or binders were not fully parsed
  H_1  (sk : SecretKey)
  H_2  (m sig : Bytes)
  H_3  (hw : KeyWellFormed sk)
  H_4  (hb : sk.b ≤ 18)
  H_5  (h : sign sk m = some sig)
  C  sig.length = SIG
  size  hypotheses=5  chars=80
  refs  syntactic_statement_refs (unelaborated)
    external  sig.length, sk.b
  witnesses  pos="heuristic_unverified_precondition(non_executable_domain)"  neg="heuristic_unverified_postcondition_non_trivial(sig.length = SIG)"

UNCHECKED_ASSUMPTIONS  public  LeanKey.Spec.foldl_length
  file  Spec/Signer.lean
  binder  α : Type
  binder  l : List α
  binder  c : Nat
  extraction  declaration modifiers, attributes, or binders were not fully parsed
  H_1  (f : Bytes → α → Bytes)
  H_2  (init : Bytes)
  H_3  (hinit : init.length = c)
  H_4  (hf : ∀ v a, v.length = c → (f v a).length = c)
  C  (l.foldl f init).length = c
  size  hypotheses=4  chars=124
  refs  syntactic_statement_refs (unelaborated)
    external  init.length, l.foldl, v.length
  witnesses  pos="heuristic_unverified_precondition(non_executable_domain)"  neg="heuristic_unverified_postcondition_non_trivial((l.foldl f init).length = init.length)"

UNCHECKED_ASSUMPTIONS  public  LeanKey.Spec.merkle_root_length
  file  Spec/Signer.lean
  binder  h : Nat
  binder  leaves : List Bytes
  extraction  declaration modifiers, attributes, or binders were not fully parsed
  H_1  (node : Nat → Nat → Bytes → Bytes)
  H_2  (hnode : ∀ z i x, (node z i x).length = N)
  H_3  (hl : Uniform N leaves)
  H_4  (hlen : leaves.length = 2 ^ h)
  C  (((merkle node h leaves).getD h []).getD 0 []).length = N
  size  hypotheses=4  chars=170
  refs  syntactic_statement_refs (unelaborated)
    external  leaves.length
  witnesses  pos="heuristic_unverified_precondition(non_executable_domain)"  neg="heuristic_unverified_postcondition_non_trivial((((merkle node h leaves).getD h []).getD 0 []).length = ∀ z i x, (nod...

UNCHECKED_ASSUMPTIONS  public  LeanKey.Spec.keygen_root_length
  file  Spec/Signer.lean
  binder  b : Nat
  extraction  declaration modifiers, attributes, or binders were not fully parsed
  H_1  (S : Bytes)
  C  ((keygen S b).2).root.length = N
  size  hypotheses=1  chars=42
  refs  syntactic_statement_refs (unelaborated)
    external  root.length
  witnesses  pos="heuristic_unverified_precondition(non_executable_domain)"  neg="heuristic_unverified_postcondition_non_trivial(((keygen S b).2).root.length = N)"

UNCHECKED_ASSUMPTIONS  public  LeanKey.Spec.publicKey_length
  file  Spec/Signer.lean
  binder  b : Nat
  extraction  declaration modifiers, attributes, or binders were not fully parsed
  H_1  (S : Bytes)
  C  (keygen S b).1.length = 2 * N
  size  hypotheses=1  chars=39
  refs  syntactic_statement_refs (unelaborated)
  witnesses  pos="heuristic_unverified_precondition(non_executable_domain)"  neg="heuristic_unverified_postcondition_non_trivial((keygen S b).1.length = 2 * N)"

UNCHECKED_ASSUMPTIONS  public  LeanKey.Spec.keygen_prf_length
  file  Spec/Signer.lean
  binder  b : Nat
  extraction  declaration modifiers, attributes, or binders were not fully parsed
  H_1  (S : Bytes)
  C  ((keygen S b).2).prf.length = 32
  size  hypotheses=1  chars=42
  refs  syntactic_statement_refs (unelaborated)
    external  prf.length
  witnesses  pos="heuristic_unverified_precondition(non_executable_domain)"  neg="heuristic_unverified_postcondition_non_trivial(((keygen S b).2).prf.length = 32)"

UNCHECKED_ASSUMPTIONS  public  LeanKey.Spec.walletStep_spec
  file  Spec/Wallet.lean
  extraction  declaration modifiers, attributes, or binders were not fully parsed
  extraction  file-local instances, notation, or shadowed standard names leave instance binders unverified
  C  WalletStepSpec walletStep
  size  hypotheses=0  chars=25
  refs  syntactic_statement_refs (unelaborated)
    local  LeanKey.Spec.walletStep  := match reserve w req with | (w₁, .reserved counter) => commit w₁ counter (signer counter req.mess…
    local  LeanKey.Spec.WalletStepSpec  := ∀ (signer : Nat → Bytes → Option Bytes) (w : Wallet) (req : Request), w.budget ≤ w.profile.limit…
  witnesses  pos="unconstrained_domain(no_preconditions)"  neg="heuristic_unverified_postcondition_non_trivial(WalletStepSpec walletStep)"

UNCHECKED_ASSUMPTIONS  public  LeanKey.Spec.run_counters_increasing
  file  Spec/Wallet.lean
  extraction  declaration modifiers, attributes, or binders were not fully parsed
  extraction  file-local instances, notation, or shadowed standard names leave instance binders unverified
  H_1  (signer : Nat → Bytes → Option Bytes)
  H_2  ∀ (reqs : List Request) (w : Wallet), w.budget ≤ w.profile.limit
  C  let (w', outs) := run signer w reqs
      w'.profile = w.profile ∧ w'.provisioned = w.provisioned ∧
      w.budget ≤ w'.budget ∧ w'.budget ≤ w'.profile.limit ∧
      (∀ out ∈ outs, ∀ c s, out = .signed c s → w.budget < c ∧ c ≤ w'.budget) ∧
      List.Pairwise CounterOrder outs
  size  hypotheses=2  chars=377
  refs  syntactic_statement_refs (unelaborated)
    local  LeanKey.Spec.Wallet.budget  := w.used + w.reserved
    local  LeanKey.Spec.run  := walletStep w req signer let (w₂, outs) := run signer w₁ reqs (w₂, out :: outs)
    local  LeanKey.Spec.CounterOrder  := ∀ c₁ s₁ c₂ s₂, o₁ = .signed c₁ s₁ → o₂ = .signed c₂ s₂ → c₁ < c₂
    external  List.Pairwise, w'.budget, w'.profile, w'.profile.limit, w'.provisioned, w.budget, w.profile, w.profile.limit, w.provisioned
  witnesses  pos="heuristic_unverified_precondition(non_executable_domain)"  neg="heuristic_unverified_postcondition_non_trivial(let (w', outs) := run signer w reqs\n      w'.profile = w.profile ∧ w...

UNCHECKED_ASSUMPTIONS  public  LeanKey.Spec.twoPhase_no_counter_reuse
  file  Spec/Wallet.lean
  extraction  declaration modifiers, attributes, or binders were not fully parsed
  extraction  file-local instances, notation, or shadowed standard names leave instance binders unverified
  H_1  (signer : Nat → Bytes → Option Bytes)
  H_2  (w : Wallet)
  H_3  (req₁ req₂ : Request)
  H_4  (hb : w.budget ≤ w.profile.limit)
  C  let (w₁, out₁) := walletStep w req₁ signer
    let (_, out₂) := walletStep w₁ req₂ signer
    (∀ c₁ s₁ c₂ s₂, out₁ = .signed c₁ s₁ → out₂ = .signed c₂ s₂ → c₁ < c₂) ∧
    (out₁ = .rejectedNoSignature → ∀ c₂ s₂, out₂ = .signed c₂ s₂ → w.budget + 1 < c₂) ∧
    (∀ r, out₁ = r →
      (r = .rejectedNotProvisioned ∨ r = .rejectedBadMessage ∨ r = .rejectedUserDeclined ∨
        r = .rejectedBudgetExhausted) →
      ∀ c₂ s₂, out₂ = .signed c₂ s₂ → c₂ = w.budget + 1)
  size  hypotheses=4  chars=532
  refs  syntactic_statement_refs (unelaborated)
    local  LeanKey.Spec.Wallet.budget  := w.used + w.reserved
    local  LeanKey.Spec.walletStep  := match reserve w req with | (w₁, .reserved counter) => commit w₁ counter (signer counter req.mess…
    external  w.budget, w.profile.limit
  witnesses  pos="heuristic_unverified_precondition(non_executable_domain)"  neg="heuristic_unverified_postcondition_non_trivial(let (w₁, out₁) := walletStep w req₁ signer\n    let (_, out₂) := wall...

UNCHECKED_ASSUMPTIONS  public  LeanKey.Spec.routing_gate_spec
  file  Spec/Wallet.lean
  extraction  declaration modifiers, attributes, or binders were not fully parsed
  extraction  file-local instances, notation, or shadowed standard names leave instance binders unverified
  H_1  (extract : Bytes → Option Request)
  C  RoutingGateSpec extract (rawStep extract)
  size  hypotheses=1  chars=64
  refs  syntactic_statement_refs (unelaborated)
    local  LeanKey.Spec.RoutingGateSpec  := ∀ signer w raw, match extract raw with | none => rawStep w raw signer = (w, .rejectedBadMessage)…
    local  LeanKey.Spec.rawStep  := match extract raw with | none => (w, .rejectedBadMessage) | some req => walletStep w req signer
  witnesses  pos="unconstrained_domain(no_preconditions)"  neg="heuristic_unverified_postcondition_non_trivial(∀ signer w raw, match extract raw with | none => (rawStep extract) w ...

UNCHECKED_ASSUMPTIONS  public  LeanKey.Spec.shown_nonAmbiguous
  file  Spec/Wallet.lean
  extraction  declaration modifiers, attributes, or binders were not fully parsed
  extraction  file-local instances, notation, or shadowed standard names leave instance binders unverified
  H_1  (txs : List Intent)
  C  DisplayNonAmbiguousOn shown txs
  size  hypotheses=1  chars=43
  refs  syntactic_statement_refs (unelaborated)
    local  LeanKey.Spec.shown  := ⟨tx.chainId, tx.to, tx.value, tx.nonce, tx.data⟩
    local  LeanKey.Spec.DisplayNonAmbiguousOn  := ∀ tx₁ ∈ txs, ∀ tx₂ ∈ txs, appMessage tx₁ ≠ appMessage tx₂ → render tx₁ ≠ render tx₂
  witnesses  pos="unconstrained_domain(no_preconditions)"  neg="heuristic_unverified_postcondition_non_trivial(∀ tx₁ ∈ txs, ∀ tx₂ ∈ txs, appMessage tx₁ ≠ appMessage tx₂ → shown tx₁...

UNCHECKED_ASSUMPTIONS  public  LeanKey.Spec.sig_layout
  file  Spec.lean
  extraction  declaration modifiers, attributes, or binders were not fully parsed
  extraction  file-local instances, notation, or shadowed standard names leave instance binders unverified
  C  SIG = N + K * (A + 1) * N + (4 + V * N + 5 * N) + (4 + V * N + 5 * N) + (4 + V * N + 18 * N)
  size  hypotheses=0  chars=92
  refs  syntactic_statement_refs (unelaborated)
  witnesses  pos="unconstrained_domain(no_preconditions)"  neg="heuristic_unverified_postcondition_non_trivial(SIG = N + K * (A + 1) * N + (4 + V * N + 5 * N) + (4 + V * N + 5 * N)...

UNCHECKED_ASSUMPTIONS  public  LeanKey.Spec.sig_offsets
  file  Spec.lean
  extraction  declaration modifiers, attributes, or binders were not fully parsed
  extraction  file-local instances, notation, or shadowed standard names leave instance binders unverified
  C  offFors = 18 ∧ offLayer 0 = 3186 ∧ offLayer 1 = 3928 ∧ offLayer 2 = 4670
  size  hypotheses=0  chars=72
  refs  syntactic_statement_refs (unelaborated)
    local  LeanKey.Spec.offFors  := N
    local  LeanKey.Spec.offLayer  := N + K * (A + 1) * N + ((LAYERS.take layer).map fun h => 4 + V * N + h * N).sum
  witnesses  pos="unconstrained_domain(no_preconditions)"  neg="heuristic_unverified_postcondition_non_trivial(N = 18 ∧ N + K * (A + 1) * N + ((LAYERS.take 0).map fun h => 4 + V * ...

UNCHECKED_ASSUMPTIONS  public  LeanKey.Spec.profile_standard
  file  Spec.lean
  extraction  declaration modifiers, attributes, or binders were not fully parsed
  extraction  file-local instances, notation, or shadowed standard names leave instance binders unverified
  C  Profile.standard.b = 10 ∧ Profile.standard.limit = 340000 ∧
      keptNodes .standard * N = 36846
  size  hypotheses=0  chars=97
  refs  syntactic_statement_refs (unelaborated)
    local  LeanKey.Spec.keptNodes  := 2 ^ (p.b + 1) - 1
    external  Profile.standard.b, Profile.standard.limit
  witnesses  pos="unconstrained_domain(no_preconditions)"  neg="heuristic_unverified_postcondition_non_trivial(Profile.standard.b = 10 ∧ Profile.standard.limit = 340000 ∧ keptNodes...

UNCHECKED_ASSUMPTIONS  public  LeanKey.Spec.profile_automated
  file  Spec.lean
  extraction  declaration modifiers, attributes, or binders were not fully parsed
  extraction  file-local instances, notation, or shadowed standard names leave instance binders unverified
  C  Profile.automated.b = 18 ∧ Profile.automated.limit = 32610000 ∧
      keptNodes .automated * N = 9437166
  size  hypotheses=0  chars=104
  refs  syntactic_statement_refs (unelaborated)
    local  LeanKey.Spec.keptNodes  := 2 ^ (p.b + 1) - 1
    external  Profile.automated.b, Profile.automated.limit
  witnesses  pos="unconstrained_domain(no_preconditions)"  neg="heuristic_unverified_postcondition_non_trivial(Profile.automated.b = 18 ∧ Profile.automated.limit = 32610000 ∧ keptN...

UNCHECKED_ASSUMPTIONS  public  LeanKey.Spec.address_spec
  file  Spec.lean
  extraction  declaration modifiers, attributes, or binders were not fully parsed
  extraction  file-local instances, notation, or shadowed standard names leave instance binders unverified
  C  AddressSpec (fun l t y k a b => adrs l t y k a b)
  size  hypotheses=0  chars=49
  refs  syntactic_statement_refs (unelaborated)
    local  LeanKey.Spec.AddressSpec  := (∀ l t y k a b, (address l t y k a b).length = 22) ∧ (∀ l₁ t₁ y₁ k₁ a₁ b₁ l₂ t₂ y₂ k₂ a₂ b₂, l₁ …
  witnesses  pos="unconstrained_domain(no_preconditions)"  neg="heuristic_unverified_postcondition_non_trivial(AddressSpec (fun l t y k a b => adrs l t y k a b))"

UNCHECKED_ASSUMPTIONS  public  LeanKey.Spec.sign_message_length
  file  Spec.lean
  extraction  declaration modifiers, attributes, or binders were not fully parsed
  extraction  file-local instances, notation, or shadowed standard names leave instance binders unverified
  H_1  (sk : SecretKey)
  H_2  (m sig : Bytes)
  H_3  (h : sign sk m = some sig)
  C  m.length = MSG_LEN
  size  hypotheses=3  chars=55
  refs  syntactic_statement_refs (unelaborated)
    external  m.length
  witnesses  pos="heuristic_unverified_precondition(non_executable_domain)"  neg="heuristic_unverified_postcondition_non_trivial(m.length = MSG_LEN)"

UNCHECKED_ASSUMPTIONS  public  LeanKey.Spec.verify_true_lengths
  file  Spec.lean
  extraction  declaration modifiers, attributes, or binders were not fully parsed
  extraction  file-local instances, notation, or shadowed standard names leave instance binders unverified
  H_1  (pk m sig : Bytes)
  H_2  (h : verify pk m sig = true)
  C  pk.length = 2 * N ∧ m.length = MSG_LEN ∧ sig.length = SIG
  size  hypotheses=2  chars=86
  refs  syntactic_statement_refs (unelaborated)
    external  m.length, pk.length, sig.length
  witnesses  pos="heuristic_unverified_precondition(non_executable_domain)"  neg="heuristic_unverified_postcondition_non_trivial(pk.length = 2 * N ∧ m.length = MSG_LEN ∧ sig.length = SIG)"

UNCHECKED_ASSUMPTIONS  public  LeanKey.Spec.signer_spec
  file  Spec.lean
  extraction  declaration modifiers, attributes, or binders were not fully parsed
  extraction  file-local instances, notation, or shadowed standard names leave instance binders unverified
  C  SignerSpec keygen sign verify
  size  hypotheses=0  chars=29
  refs  syntactic_statement_refs (unelaborated)
    local  LeanKey.Spec.SignerSpec  := (∀ S b, (keygen S b).1.length = 2 * N ∧ ((keygen S b).2).b = b ∧ KeyWellFormed (keygen S b).2 ∧ …
  witnesses  pos="unconstrained_domain(no_preconditions)"  neg="heuristic_unverified_postcondition_non_trivial(SignerSpec keygen sign verify)"

UNCHECKED_ASSUMPTIONS  public  LeanKey.Spec.digits_lt
  file  Spec.lean
  extraction  declaration modifiers, attributes, or binders were not fully parsed
  extraction  file-local instances, notation, or shadowed standard names leave instance binders unverified
  H_1  (P : Bytes)
  H_2  (layer tree leaf : Nat)
  H_3  (M counter : Bytes)
  C  ∀ d ∈ digits P layer tree leaf M counter, d < W
  size  hypotheses=3  chars=63
  refs  syntactic_statement_refs (unelaborated)
  witnesses  pos="heuristic_unverified_precondition(non_executable_domain)"  neg="heuristic_unverified_postcondition_non_trivial(∀ d ∈ digits P layer tree leaf M counter, d < W)"

UNCHECKED_ASSUMPTIONS  public  LeanKey.Spec.wots_digit_spec
  file  Spec.lean
  extraction  declaration modifiers, attributes, or binders were not fully parsed
  extraction  file-local instances, notation, or shadowed standard names leave instance binders unverified
  C  WotsDigitSpec wotsPkFromSig
  size  hypotheses=0  chars=27
  refs  syntactic_statement_refs (unelaborated)
    local  LeanKey.Spec.WotsDigitSpec  := ∀ P layer tree leaf M sig pk, pkFromSig P layer tree leaf M sig = some pk → (digits P layer tree…
  witnesses  pos="unconstrained_domain(no_preconditions)"  neg="heuristic_unverified_postcondition_non_trivial(∀ P layer tree leaf M sig pk, wotsPkFromSig P layer tree leaf M sig =...

UNCHECKED_ASSUMPTIONS  public  LeanKey.Spec.appMessage_length
  file  Spec.lean
  extraction  declaration modifiers, attributes, or binders were not fully parsed
  extraction  file-local instances, notation, or shadowed standard names leave instance binders unverified
  H_1  (tx : Intent)
  C  (appMessage tx).length = MSG_LEN
  size  hypotheses=1  chars=39
  refs  syntactic_statement_refs (unelaborated)
    local  LeanKey.Spec.appMessage  := be 4 tx.chainId ++ keccak256 (intentBytes tx)
  witnesses  pos="heuristic_unverified_precondition(non_executable_domain)"  neg="heuristic_unverified_postcondition_non_trivial((appMessage tx).length = MSG_LEN)"

UNCHECKED_ASSUMPTIONS  public  LeanKey.Spec.appMessage_chainId
  file  Spec.lean
  extraction  declaration modifiers, attributes, or binders were not fully parsed
  extraction  file-local instances, notation, or shadowed standard names leave instance binders unverified
  H_1  (tx : Intent)
  C  toNat ((appMessage tx).take 4) = tx.chainId % 2 ^ 32
  size  hypotheses=1  chars=59
  refs  syntactic_statement_refs (unelaborated)
    local  LeanKey.Spec.appMessage  := be 4 tx.chainId ++ keccak256 (intentBytes tx)
    external  tx.chainId
  witnesses  pos="heuristic_unverified_precondition(non_executable_domain)"  neg="heuristic_unverified_postcondition_non_trivial(toNat ((appMessage tx).take 4) = tx.chainId % 2 ^ 32)"

UNCHECKED_ASSUMPTIONS  public  LeanKey.Spec.appMessage_ne_of_chainId
  file  Spec.lean
  extraction  declaration modifiers, attributes, or binders were not fully parsed
  extraction  file-local instances, notation, or shadowed standard names leave instance binders unverified
  H_1  (c₁ c₂ : Nat)
  H_2  (h₁ : c₁ < 2 ^ 32)
  H_3  (h₂ : c₂ < 2 ^ 32)
  H_4  (hne : c₁ ≠ c₂)
  H_5  (i₁ i₂ : Bytes)
  C  be 4 c₁ ++ keccak256 i₁ ≠ be 4 c₂ ++ keccak256 i₂
  size  hypotheses=5  chars=91
  refs  syntactic_statement_refs (unelaborated)
  witnesses  pos="heuristic_unverified_precondition(non_executable_domain)"  neg="heuristic_unverified_postcondition_non_trivial(be 4 c₁ ++ keccak256 i₁ ≠ be 4 c₂ ++ keccak256 i₂)"

UNCHECKED_ASSUMPTIONS  public  LeanKey.Spec.intentBytes_injective
  file  Spec.lean
  extraction  declaration modifiers, attributes, or binders were not fully parsed
  extraction  file-local instances, notation, or shadowed standard names leave instance binders unverified
  H_1  (tx₁ tx₂ : Intent)
  H_2  (h₁ : Admitted tx₁)
  H_3  (h₂ : Admitted tx₂)
  H_4  (h : intentBytes tx₁ = intentBytes tx₂)
  C  tx₁.to = tx₂.to ∧ tx₁.value = tx₂.value ∧ tx₁.nonce = tx₂.nonce ∧ tx₁.data = tx₂.data
  size  hypotheses=4  chars=152
  refs  syntactic_statement_refs (unelaborated)
    local  LeanKey.Spec.Admitted  := tx.chainId < 2 ^ 32 ∧ tx.to.length = 20 ∧ tx.value < 2 ^ 256 ∧ tx.nonce < 2 ^ 64
    local  LeanKey.Spec.intentBytes  := tx.to ++ be 32 tx.value ++ be 8 tx.nonce ++ tx.data
    external  tx₁.data, tx₁.nonce, tx₁.to, tx₁.value, tx₂.data, tx₂.nonce, tx₂.to, tx₂.value
  witnesses  pos="heuristic_unverified_precondition(non_executable_domain)"  neg="heuristic_unverified_postcondition_non_trivial(tx₁.to = tx₂.to ∧ tx₁.value = tx₂.value ∧ tx₁.nonce = tx₂.nonce ∧ tx₁...

UNCHECKED_ASSUMPTIONS  public  LeanKey.Spec.mapping_spec
  file  Spec.lean
  extraction  declaration modifiers, attributes, or binders were not fully parsed
  extraction  file-local instances, notation, or shadowed standard names leave instance binders unverified
  C  MappingSpec appMessage
  size  hypotheses=0  chars=22
  refs  syntactic_statement_refs (unelaborated)
    local  LeanKey.Spec.appMessage  := be 4 tx.chainId ++ keccak256 (intentBytes tx)
    local  LeanKey.Spec.MappingSpec  := (∀ tx, Admitted tx → (message tx).length = MSG_LEN) ∧ (∀ tx, Admitted tx → toNat ((message tx).t…
  witnesses  pos="unconstrained_domain(no_preconditions)"  neg="heuristic_unverified_postcondition_non_trivial(MappingSpec appMessage)"

UNCHECKED_ASSUMPTIONS  public  LeanKey.Spec.comboHash_lane_spec
  file  Spec.lean
  extraction  declaration modifiers, attributes, or binders were not fully parsed
  extraction  file-local instances, notation, or shadowed standard names leave instance binders unverified
  C  ComboHashLaneSpec packLane unpackLane
  size  hypotheses=0  chars=37
  refs  syntactic_statement_refs (unelaborated)
    local  LeanKey.Spec.ComboHashLaneSpec  := (∀ (opt3MsgSwap : Bool) (lane : UInt64), let hi32 : UInt32 := (lane >>> 32).toUInt32 let lo32 : …
    local  LeanKey.Spec.packLane  := if swap then ((lane >>> 32).toUInt32, lane.toUInt32) else (lane.toUInt32, (lane >>> 32).toUInt32…
    local  LeanKey.Spec.unpackLane  := if swap then (wOdd.toUInt64 <<< 32) ||| wEven.toUInt64 else (wEven.toUInt64 <<< 32) ||| wOdd.toU…
  witnesses  pos="unconstrained_domain(no_preconditions)"  neg="heuristic_unverified_postcondition_non_trivial(ComboHashLaneSpec packLane unpackLane)"
