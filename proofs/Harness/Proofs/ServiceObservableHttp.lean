import Harness.Proofs.SpecSupport.Service.HttpStream

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Http.Cpu

def PositiveReads (blocks : List Bytes) : Prop :=
  ∀ b ∈ blocks, 0 < b.length ∧ b.length ≤ 16384

structure Alternate (s t : Input) : Prop where
  same : stream s = stream t
  count : s.metadata = t.metadata
  sizes : PositiveReads t.blocks

namespace Alternate

variable {s t u : Input} {c : UInt8} {n : Nat} {bs : Bytes} {m : Mode}

theorem bump (same : Alternate s t) :
    Alternate {s with metadata := s.metadata+1} {t with metadata := t.metadata+1} :=
  ⟨same.same,congrArg Nat.succ same.count,same.sizes⟩

private theorem take_count (ok : Http.take s = some (c,u)) : s.metadata = u.metadata := by
  obtain ⟨p,b,k⟩ := s
  cases p with
  | cons a as =>
    obtain ⟨_,rfl⟩ := Prod.mk.inj (Option.some.inj ok)
    rfl
  | nil =>
    cases b with
    | nil => contradiction
    | cons first rest =>
      cases first with
      | nil => contradiction
      | cons a as =>
        simp only [Http.take] at ok
        split at ok
        · obtain ⟨_,rfl⟩ := Prod.mk.inj (Option.some.inj ok)
          rfl
        · contradiction

theorem byte (same : Alternate s t) (ok : Http.take s = some (c,u)) :
    ∃ v, Http.take t = some (c,v) ∧ Alternate u v := by
  have h := (take_stream ok).symm.trans same.same
  have k := (take_count ok).symm.trans same.count
  obtain ⟨p,b,i⟩ := t
  have sizes : PositiveReads b := same.sizes
  cases p with
  | cons a as =>
    obtain ⟨rfl,tail⟩ := List.cons.inj h
    exact ⟨_,rfl,tail,k,sizes⟩
  | nil =>
    cases b with
    | nil => contradiction
    | cons first rest =>
      have pos := sizes first List.mem_cons_self
      cases first with
      | nil => exact False.elim (Nat.lt_irrefl 0 pos.1)
      | cons a as =>
        have bound : as.length < 16384 := pos.2
        obtain ⟨rfl,tail⟩ := List.cons.inj h
        refine ⟨⟨as,rest,i⟩,by simp [Http.take,bound],tail,k,?_⟩
        intro b mem
        exact sizes b (List.mem_cons_of_mem _ mem)

theorem bytes (same : Alternate s t) (ok : data n s = some (bs,u)) :
    ∃ v, data n t = some (bs,v) ∧ Alternate u v := by
  induction n generalizing s t bs with
  | zero =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ok)
    exact ⟨_,rfl,same⟩
  | succ n ih =>
    rw [data] at ok
    split at ok
    · contradiction
    rename_i a p read
    obtain ⟨q,step,next⟩ := same.byte read
    rw [data,step]
    cases tail : data n p with
    | none => simp [tail] at ok
    | some pair =>
      obtain ⟨rest,w⟩ := pair
      simp only [tail,Option.map_some,Option.some.injEq,Prod.mk.injEq] at ok
      obtain ⟨rfl,rfl⟩ := ok
      obtain ⟨v,h,done⟩ := ih next tail
      exact ⟨v,by simp [h],done⟩

theorem line (same : Alternate s t) (ok : lineLoop n s = some (bs,u)) :
    ∃ v, lineLoop n t = some (bs,v) ∧ Alternate u v := by
  induction n generalizing s t bs with
  | zero => contradiction
  | succ n ih =>
    rw [lineLoop] at ok
    rw [lineLoop,← same.count]
    split at ok
    · contradiction
    rename_i room
    rw [ite_eq_right room,same.count]
    split at ok
    · contradiction
    rename_i a p read
    obtain ⟨q,step,next⟩ := same.bump.byte read
    rw [step]
    simp only
    split at ok
    · rename_i cr
      rw [ite_eq_left cr]
      split at ok
      · rename_i w lf
        obtain ⟨v,newlf,done⟩ := next.byte lf
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ok)
        exact ⟨v,by simp [newlf],done⟩
      · contradiction
    · rename_i notcr
      rw [ite_eq_right notcr]
      split at ok
      · rename_i valid
        rw [ite_eq_left valid]
        cases tail : lineLoop n p with
        | none => simp [tail] at ok
        | some pair =>
          obtain ⟨rest,w⟩ := pair
          simp only [tail,Option.map_some,Option.some.injEq,Prod.mk.injEq] at ok
          obtain ⟨rfl,rfl⟩ := ok
          obtain ⟨v,h,done⟩ := ih next tail
          exact ⟨v,by simp [h],done⟩
      · contradiction

theorem get (same : Alternate s t) (ok : getLine s = some (bs,u)) :
    ∃ v, getLine t = some (bs,v) ∧ Alternate u v :=
  same.line (n := 8193) ok

theorem fields {f : Fields} (same : Alternate s t) (ok : headers n f s = some (m,u)) :
    ∃ v, headers n f t = some (m,v) ∧ Alternate u v := by
  induction n generalizing s t f with
  | zero => contradiction
  | succ n ih =>
    rw [headers] at ok
    split at ok
    · contradiction
    rename_i b p read
    obtain ⟨q,step,next⟩ := same.get read
    rw [headers,step]
    simp only
    split at ok
    · rename_i blank
      rw [ite_eq_left blank]
      split at ok
      · rename_i json
        rw [ite_eq_left json]
        cases val : f.framing with
        | none => simp [val] at ok
        | some mode =>
          simp only [val,Option.map_some,Option.some.injEq,Prod.mk.injEq] at ok
          obtain ⟨rfl,rfl⟩ := ok
          exact ⟨q,rfl,next⟩
      · contradiction
    · rename_i full
      rw [ite_eq_right full]
      split at ok
      · contradiction
      split at ok
      · contradiction
      exact ih next ok

theorem head (same : Alternate s t) (ok : readHead s = some (m,u)) :
    ∃ v, readHead t = some (m,v) ∧ Alternate u v := by
  rw [readHead] at ok
  split at ok
  · contradiction
  rename_i b p read
  obtain ⟨q,step,next⟩ := same.get read
  rw [readHead,step]
  split at ok
  · rename_i status
    simpa only [status,↓reduceIte] using next.fields ok
  · contradiction

theorem chunked {used : Nat} (same : Alternate s t) (ok : chunks n used s = some (bs,u)) :
    ∃ v, chunks n used t = some (bs,v) ∧ Alternate u v := by
  induction n generalizing s t bs used with
  | zero => contradiction
  | succ n ih =>
    rw [chunks] at ok
    split at ok
    · contradiction
    rename_i b p read
    obtain ⟨q,step,next⟩ := same.get read
    rw [chunks,step]
    split at ok
    · contradiction
    rename_i size field
    simp only [field]
    split at ok
    · contradiction
    rename_i bound
    rw [ite_eq_right bound]
    split at ok
    · rename_i last
      rw [ite_eq_left last]
      split at ok
      · rename_i w empty
        obtain ⟨v,stop,done⟩ := next.get empty
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ok)
        exact ⟨v,by rw [stop],done⟩
      · contradiction
    · rename_i more
      rw [ite_eq_right more]
      split at ok
      · contradiction
      rename_i part a block
      obtain ⟨a',block',next'⟩ := next.bytes block
      rw [block']
      split at ok
      · rename_i h cr
        obtain ⟨h',cr',afterCR⟩ := next'.byte cr
        simp only [cr']
        split at ok
        · rename_i w lf
          obtain ⟨w',lf',afterLF⟩ := afterCR.byte lf
          simp only [lf']
          cases rest : chunks n (used+size) w with
          | none => simp [rest] at ok
          | some pair =>
            obtain ⟨suffix,z⟩ := pair
            simp only [rest,Option.map_some,Option.some.injEq,Prod.mk.injEq] at ok
            obtain ⟨rfl,rfl⟩ := ok
            obtain ⟨v,tail,done⟩ := ih afterLF rest
            exact ⟨v,by simp [tail],done⟩
        · contradiction
      · contradiction

theorem body (same : Alternate s t) (ok : entity m s = some (bs,u)) :
    ∃ v, entity m t = some (bs,v) ∧ Alternate u v := by
  cases m with
  | counted n => exact same.bytes (n := n) ok
  | chunked => exact same.chunked (n := 8192) (used := 0) ok

end Alternate

def CompleteReply (xs : List Bytes) (raw : Bytes) : Prop :=
  ∃ m s n, readHead ⟨[],xs,0⟩ = some (m,s) ∧ entity m s = some (raw,⟨[],[],n⟩)

theorem CompleteReply.reblock {xs ys : List Bytes} {raw : Bytes}
    (ok : CompleteReply xs raw) (same : xs.flatten = ys.flatten) (sizes : PositiveReads ys) :
    Http.response ys = raw := by
  obtain ⟨m,s,n,head,body⟩ := ok
  have start : Alternate ⟨[],xs,0⟩ ⟨[],ys,0⟩ := ⟨same,rfl,sizes⟩
  obtain ⟨t,head',next⟩ := start.head head
  obtain ⟨u,body',done⟩ := next.body body
  have empty : u.pending = [] := (List.append_eq_nil_iff.mp done.same.symm).1
  rw [Http.response,head']
  simp only [body',empty,↓reduceIte]

end JobChannel.HTTPS.Agent.ServiceElf.Http.Cpu
