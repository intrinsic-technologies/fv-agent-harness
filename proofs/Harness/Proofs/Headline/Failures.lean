import Harness.Proofs.ServiceHttpResult
import Harness.Spec.Service.Main
import Harness.Proofs.ServiceObservableResponse
import Harness.Spec.Service.Observable

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace JobChannel.HTTPS.Agent.ServiceElf.Http.Cpu

namespace FailedRefill

private def pad (s : Input) : Input := {s with blocks := s.blocks ++ [[]]}

private def extend {α : Type} (p : α × Input) : α × Input := (p.1,pad p.2)

private theorem byte (s : Input) : Http.take (pad s) = (Http.take s).map extend := by
  obtain ⟨p,b,m⟩ := s
  cases p with
  | cons => rfl
  | nil =>
    cases b with
    | nil => rfl
    | cons first rest =>
      cases first with
      | nil => rfl
      | cons c cs =>
        by_cases h : cs.length < 16384 <;> simp [Http.take,pad,extend,h]

private theorem bytes (n : Nat) (s : Input) : data n (pad s) = (data n s).map extend := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [data,data,byte]
    cases Http.take s with
    | none => rfl
    | some pair =>
      obtain ⟨c,t⟩ := pair
      simp only [Option.map_some,extend]
      rw [ih]
      cases data n t <;> rfl

private theorem line (n : Nat) (s : Input) :
    lineLoop n (pad s) = (lineLoop n s).map extend := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [lineLoop,lineLoop]
    rw [show (pad s).metadata = s.metadata from rfl]
    split
    · rfl
    rw [show {pad s with metadata := s.metadata + 1} =
      pad {s with metadata := s.metadata + 1} from rfl,byte]
    cases Http.take {s with metadata := s.metadata + 1} with
    | none => rfl
    | some pair =>
      obtain ⟨c,t⟩ := pair
      simp only [Option.map_some,extend]
      split
      · rw [byte]
        cases Http.take t with
        | none => rfl
        | some pair =>
          obtain ⟨d,u⟩ := pair
          by_cases h : d = 10
          · subst d; rfl
          · simp [extend,h]
      · split
        · rw [ih]
          cases lineLoop n t <;> rfl
        · rfl

private theorem readLine (s : Input) : getLine (pad s) = (getLine s).map extend :=
  line 8193 s

private theorem fields (n : Nat) (f : Fields) (s : Input) :
    headers n f (pad s) = (headers n f s).map extend := by
  induction n generalizing f s with
  | zero => rfl
  | succ n ih =>
    rw [headers,headers,readLine]
    cases getLine s with
    | none => rfl
    | some pair =>
      obtain ⟨b,t⟩ := pair
      simp only [Option.map_some,extend]
      split
      · split
        · cases f.framing <;> rfl
        · rfl
      · cases splitField b with
        | none => rfl
        | some pair =>
          obtain ⟨k,v⟩ := pair
          simp only
          cases field f k v with
          | none => rfl
          | some f' => exact ih f' t

private theorem head (s : Input) : readHead (pad s) = (readHead s).map extend := by
  rw [readHead,readHead,readLine]
  cases getLine s with
  | none => rfl
  | some pair =>
    obtain ⟨b,t⟩ := pair
    simp only [Option.map_some,extend]
    split
    · exact fields 128 _ t
    · rfl

private theorem chunked (n used : Nat) (s : Input) :
    chunks n used (pad s) = (chunks n used s).map extend := by
  induction n generalizing used s with
  | zero => rfl
  | succ n ih =>
    rw [chunks,chunks,readLine]
    cases getLine s with
    | none => rfl
    | some pair =>
      obtain ⟨b,t⟩ := pair
      simp only [Option.map_some,extend]
      cases sizeOfField b 16 with
      | none => rfl
      | some size =>
        simp only
        split
        · rfl
        split
        · rw [readLine]
          cases getLine t with
          | none => rfl
          | some pair =>
            obtain ⟨l,u⟩ := pair
            cases l <;> rfl
        rw [bytes]
        cases data size t with
        | none => rfl
        | some pair =>
          obtain ⟨part,u⟩ := pair
          simp only [Option.map_some,extend]
          rw [byte]
          cases Http.take u with
          | none => rfl
          | some pair =>
            obtain ⟨c,v⟩ := pair
            by_cases cr : c = 13
            · subst c
              simp only [Option.map_some,extend]
              rw [byte]
              cases Http.take v with
              | none => rfl
              | some pair =>
                obtain ⟨d,w⟩ := pair
                by_cases lf : d = 10
                · subst d
                  simp only [Option.map_some,extend]
                  rw [ih]
                  cases chunks n (used+size) w <;> rfl
                · simp [extend,lf]
            · simp [extend,cr]

private theorem body (m : Mode) (s : Input) : entity m (pad s) = (entity m s).map extend := by
  cases m with
  | counted n => exact bytes n s
  | chunked => exact chunked 8192 0 s

theorem unchanged (xs : List Bytes) : Http.response (xs ++ [[]]) = Http.response xs := by
  rw [Http.response,Http.response,show (⟨[],xs ++ [[]],0⟩ : Input) = pad ⟨[],xs,0⟩ from rfl,head]
  cases readHead ⟨[],xs,0⟩ with
  | none => rfl
  | some pair =>
    obtain ⟨m,s⟩ := pair
    simp only [Option.map_some,extend]
    rw [body]
    cases entity m s <;> rfl

theorem none (xs : List Bytes) (used : AllBlocksUsed (xs ++ [[]])) :
    Http.response xs = [] := by
  rw [Http.response]
  cases h : readHead ⟨[],xs,0⟩ with
  | none => rfl
  | some pair =>
    obtain ⟨m,s⟩ := pair
    simp only
    cases b : entity m s with
    | none => rfl
    | some pair =>
      obtain ⟨raw,last⟩ := pair
      have hd : readHead ⟨[],xs ++ [[]],0⟩ = some (m,pad s) := by
        rw [show (⟨[],xs ++ [[]],0⟩ : Input) = pad ⟨[],xs,0⟩ from rfl,head,h]
        rfl
      have e : entity m (pad s) = some (raw,pad last) := by
        rw [body,b]
        rfl
      have all := used _ _ _ _ hd e
      simp [pad] at all

end FailedRefill

end JobChannel.HTTPS.Agent.ServiceElf.Http.Cpu

namespace JobChannel.HTTPS.Agent.ServiceElf.Http.Cpu

open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {key body : Bytes} {es : List (Secure.Event σ)}

end JobChannel.HTTPS.Agent.ServiceElf.Http.Cpu

namespace JobChannel.HTTPS.Agent.ServiceElf.Http.Cpu

namespace Used

variable {s t : Input} {xs : Bytes} {n : Nat} {m : Mode}

private theorem byte {c : UInt8} (ok : Http.take s = some (c,t))
    (bad : [] ∈ s.blocks) : [] ∈ t.blocks := by
  obtain ⟨p,b,k⟩ := s
  cases p with
  | cons a tail =>
    obtain ⟨_,rfl⟩ := Prod.mk.inj (Option.some.inj ok)
    exact bad
  | nil =>
    cases b with
    | nil => contradiction
    | cons first rest =>
      cases first with
      | nil => contradiction
      | cons a tail =>
        simp only [Http.take] at ok
        split at ok
        · obtain ⟨_,rfl⟩ := Prod.mk.inj (Option.some.inj ok)
          exact (List.mem_cons.mp bad).resolve_left (by simp)
        · contradiction

private theorem bytes (ok : data n s = some (xs,t)) (bad : [] ∈ s.blocks) :
    [] ∈ t.blocks := by
  induction n generalizing s xs with
  | zero =>
    obtain ⟨_,rfl⟩ := Prod.mk.inj (Option.some.inj ok)
    exact bad
  | succ n ih =>
    rw [data] at ok
    split at ok
    · contradiction
    rename_i c p read
    cases e : data n p with
    | none => simp [e] at ok
    | some pair =>
      obtain ⟨tail,u⟩ := pair
      simp only [e,Option.map_some,Option.some.injEq,Prod.mk.injEq] at ok
      obtain ⟨_,rfl⟩ := ok
      exact ih e (byte read bad)

private theorem line (ok : lineLoop n s = some (xs,t)) (bad : [] ∈ s.blocks) :
    [] ∈ t.blocks := by
  induction n generalizing s xs with
  | zero => contradiction
  | succ n ih =>
    rw [lineLoop] at ok
    split at ok
    · contradiction
    split at ok
    · contradiction
    rename_i c p read
    have next := byte read bad
    split at ok
    · split at ok
      · rename_i u lf
        obtain ⟨_,rfl⟩ := Prod.mk.inj (Option.some.inj ok)
        exact byte lf next
      · contradiction
    · split at ok
      · cases e : lineLoop n p with
        | none => simp [e] at ok
        | some pair =>
          obtain ⟨tail,u⟩ := pair
          simp only [e,Option.map_some,Option.some.injEq,Prod.mk.injEq] at ok
          obtain ⟨_,rfl⟩ := ok
          exact ih e next
      · contradiction

private theorem get (ok : getLine s = some (xs,t)) (bad : [] ∈ s.blocks) :
    [] ∈ t.blocks := line (n := 8193) ok bad

private theorem fields {f : Fields} (ok : headers n f s = some (m,t)) (bad : [] ∈ s.blocks) :
    [] ∈ t.blocks := by
  induction n generalizing s f with
  | zero => contradiction
  | succ n ih =>
    rw [headers] at ok
    split at ok
    · contradiction
    rename_i b p read
    have next := get read bad
    split at ok
    · split at ok
      · cases e : f.framing with
        | none => simp [e] at ok
        | some v =>
          simp only [e,Option.map_some,Option.some.injEq,Prod.mk.injEq] at ok
          obtain ⟨_,rfl⟩ := ok
          exact next
      · contradiction
    · split at ok
      · contradiction
      split at ok
      · contradiction
      exact ih ok next

private theorem head (ok : readHead s = some (m,t)) (bad : [] ∈ s.blocks) :
    [] ∈ t.blocks := by
  rw [readHead] at ok
  split at ok
  · contradiction
  rename_i b p read
  split at ok
  · exact fields ok (get read bad)
  · contradiction

private theorem chunked {used : Nat} (ok : chunks n used s = some (xs,t))
    (bad : [] ∈ s.blocks) : [] ∈ t.blocks := by
  induction n generalizing s xs used with
  | zero => contradiction
  | succ n ih =>
    rw [chunks] at ok
    split at ok
    · contradiction
    rename_i b p read
    have next := get read bad
    split at ok
    · contradiction
    rename_i size field
    split at ok
    · contradiction
    split at ok
    · split at ok
      · rename_i u empty
        obtain ⟨_,rfl⟩ := Prod.mk.inj (Option.some.inj ok)
        exact get empty next
      · contradiction
    · split at ok
      · contradiction
      rename_i part u block
      split at ok
      · rename_i v cr
        split at ok
        · rename_i w lf
          cases e : chunks n (used+size) w with
          | none => simp [e] at ok
          | some pair =>
            obtain ⟨tail,z⟩ := pair
            simp only [e,Option.map_some,Option.some.injEq,Prod.mk.injEq] at ok
            obtain ⟨_,rfl⟩ := ok
            exact ih e (byte lf (byte cr (bytes block next)))
        · contradiction
      · contradiction

private theorem body (ok : entity m s = some (xs,t)) (bad : [] ∈ s.blocks) :
    [] ∈ t.blocks := by
  cases m with
  | counted n => exact bytes (n := n) ok bad
  | chunked => exact chunked (n := 8192) (used := 0) ok bad

end Used

end JobChannel.HTTPS.Agent.ServiceElf.Http.Cpu
