import Harness.Proofs.Controller.Fragment

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
namespace JobChannel.Controller
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u : X86.State σ}

variable {img : ByteArray} {code : Region} {i j n k lo hi pos : Nat}
  {origin a b root : X86.State σ} {x y v : Word} {d data raw : Bytes} {vs : List Word}
variable [DataModel σ]

def total (pos n : Nat) := if pos+n ≤ maxRequest then pos+n else pos
def after (prior raw : Bytes) (n : Nat) :=
  if prior.length+n ≤ maxRequest then prior ++ raw else prior
def success (pos n : Nat) : Word := if pos+n ≤ maxRequest then 1 else 0

structure Assembled (s : X86.State σ) (prior raw : Bytes) (n : Nat) : Prop where
  count : memLoad s.external usedAddr 32 = word32 (total prior.length n)
  bytes : Resident s.external requestAddr (after prior raw n)
  result : gpr s 0 = success prior.length n

structure Modified (s t : X86.State σ) (pos n : Nat) : Prop where
  delta : Binary.Change s t usedAddr.toNat (requestAddr.toNat+maxRequest)
  rejected : maxRequest < pos+n → t.external = s.external

omit [Bindings] translation events [MemoryModel σ] [DataModel σ] in
theorem afterBound (fit : d.length+n ≤ maxRequest) (small : raw.length ≤ n) :
    requestAddr.toNat + (d++raw).length ≤ 2^64 := by
  change 0x100002010 + (d++raw).length ≤ 2^64
  rw [List.length_append]
  unfold maxRequest at fit
  omega

theorem aboveBytes (h : Binary.Change s t lo hi) (before : hi ≤ x.toNat)
    (small : x.toNat + raw.length ≤ 2^64) (src : Resident s.external x raw) :
    Resident t.external x raw := by
  refine src.kept (Nat.le_refl _) ?_
  intro j hj
  exact h.other _ (.inr (by rw [bumpNat (by omega)]; omega))

variable [Separate σ]

theorem appendFit (file : appendCode.found img)
    (p : Placed img s 0x47c) (m : Measured origin s x d.length n)
    (fit : d.length+n ≤ maxRequest) (src : Fragment s x d.length n raw)
    (earlier : Resident s.external requestAddr d)
    (write : DataWritable s usedAddr 4) (space : Span s requestAddr maxRequest) :
    ∃ t, Placed img t 0x4b2 ∧ Compiled.Route appendCode s t ∧ Steady origin t ∧
      Modified s t d.length n ∧ Assembled t d raw n := by
  have low := requestOffset (pos := d.length) (by omega)
  have addr : requestAddr.toNat+d.length < 2^64 := by
    change 0x100002010 + d.length < 2^64
    unfold maxRequest at fit
    omega
  have room := space.part fit addr
  obtain ⟨a,pa,path,endAt,bytes,value⟩ := copyOrReserve file p m fit src room
  obtain ⟨t,pt,rest,keep,result,counter,len⟩ :=
    finish file pa endAt fit (bytes.write write)
  have small : raw.length ≤ n := by rw [src.size]; split <;> omega
  have before := bytes.resident earlier (Nat.le_of_eq low.symm) (Nat.le_of_lt (bump requestAddr d.length).isLt)
  have saved := aboveBytes counter (x := requestAddr) (by decide) (afterBound fit small) (before.append value)
  have delta : Binary.Change s t usedAddr.toNat (requestAddr.toNat+maxRequest) := by
    have ahead : usedAddr.toNat + 4 ≤ requestAddr.toNat := by decide
    exact (bytes.expand (by omega) (by omega)).then (counter.expand (Nat.le_refl _) (by omega))
  refine ⟨t,pt,path.join rest,keep,⟨delta,fun fail => (Nat.not_lt_of_ge fit fail).elim⟩,?_⟩
  exact ⟨by rw [total,ite_eq_left fit,len],by rw [after,ite_eq_left fit]; exact saved,
    by rw [success,ite_eq_left fit,result]⟩

end JobChannel.Controller
