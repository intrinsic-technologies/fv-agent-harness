import Harness.Proofs.Controller.Index
import Harness.Proofs.Controller.AppendStart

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

def Steady (s t : X86.State σ) := Keep s t [0,1,2,5,8,9,10]

omit [Bindings] translation events [MemoryModel σ] [DataModel σ] in
theorem Steady.refl (s : X86.State σ) : Steady s s := fun _ _ => rfl

omit [Bindings] translation events [MemoryModel σ] [DataModel σ] in
theorem Steady.same (h : Steady s t) (e : gpr u = gpr t) : Steady s u :=
  fun j free => by rw [e]; exact h j free

omit [Bindings] translation events [MemoryModel σ] [DataModel σ] in
theorem Steady.write (h : Steady s t) {r : Reg}
    (e : gpr u = setReg (gpr t) r v) (ok : r ∈ ([0,1,2,5,8,9,10] : List Reg) := by decide) :
    Steady s u := by
  intro j free
  have ne : j ≠ r := fun eq => free (eq.symm ▸ ok)
  rw [e]; simp only [setReg,ne,↓reduceIte]
  exact h j free

structure Arguments (s : X86.State σ) (x : Word) (pos n : Nat) : Prop where
  src : gpr s 7 = x
  size : dword s 6 = word32 n
  small : n < 2^32
  valid : pos ≤ maxRequest
  read : DataReadable s usedAddr 4
  used : memLoad s.external usedAddr 32 = word32 pos

def tested (pos n : Nat) := if pos+n ≤ maxRequest then 0x47c else 0x4b2

structure Measured (origin s : X86.State σ) (x : Word) (pos n : Nat) : Prop where
  keep : Steady origin s
  src : gpr s 7 = x
  arg : dword s 6 = word32 n
  start : gpr s 1 = word pos
  len : gpr s 2 = word n
  result : gpr s 0 = 0

omit [Bindings] translation events [MemoryModel σ] [DataModel σ] in
theorem capacity (pos n : Nat) (ok : pos ≤ maxRequest) (small : n < 2^32) :
    (if decide ((0x200000 - word pos).toNat < (word n).toNat) then 0x4b2 else 0x47c) =
      tested pos n := by
  have le : word pos ≤ (0x200000 : Word) := by
    change (word pos).toNat ≤ maxRequest
    unfold maxRequest at *
    rw [natWord (by omega)]
    exact ok
  unfold tested maxRequest at *
  rw [BitVec.toNat_sub_of_le le,natWord (by omega),natWord (by omega)]
  change (if decide (2097152 - pos < n) then _ else _) = _
  split <;> split <;> simp_all <;> omega

theorem measure (p : Site appendCode s 0x461) (args : Arguments s x pos n) :
    ∃ t, Compiled.Cursor appendCode s t (tested pos n) ∧ Measured s t x pos n := by
  obtain ⟨a,pa,ea⟩ := at461 (Compiled.start p)
  obtain ⟨b,pb,eb⟩ := at464 pa
  have available : DataReadable b usedAddr 4 := by
    exact (Binary.Change.still (lo := 0) (hi := 0) pb.mem).read args.read
  obtain ⟨c,pc,ec⟩ := at466 pb available
  obtain ⟨d,pd,ed⟩ := at46c pc
  obtain ⟨e,pe,ee⟩ := at472 pd
  obtain ⟨f,pf,ef⟩ := at475 pe
  obtain ⟨g,pg,eg,cmp⟩ := at477 pf
  obtain ⟨t,pt,et⟩ := at47a pg
  have keep := (((((((Steady.refl s).write ea).write eb).write ec).write ed).write ee).write ef)
  have size : gpr b 2 = word n := by
    rw [eb]
    change (dword a 6).setWidth 64 = _
    have same : dword a 6 = word32 n := by rw [dword,ea]; exact args.size
    rw [same,widen32 args.small]
  have start : gpr c 1 = word pos := by
    rw [ec,pb.mem]
    change (memLoad s.external usedAddr 32).setWidth 64 = _
    have ok := args.valid
    unfold maxRequest at ok
    rw [args.used,widen32 (by omega)]
  have len : gpr f 2 = word n := by rw [ef,ee,ed,ec]; exact size
  have limit : gpr f 8 = 0x200000 - word pos := by
    rw [ef,ee,ed]
    change 0x200000 - gpr c 1 = _
    rw [start]
  rw [cmp,limit,len,capacity pos n args.valid args.small] at pt
  refine ⟨t,pt,(keep.same eg).same et,?_,?_,?_,?_,?_⟩
  · exact (((keep.same eg).same et) 7 (by decide)).trans args.src
  · rw [dword,et,eg,ef,ee,ed,ec,eb,ea]; exact args.size
  · rw [et,eg,ef,ee,ed]; exact start
  · rw [et,eg]; exact len
  · rw [et,eg,ef]
    change (dword e 0 ^^^ dword e 0).setWidth 64 = 0
    simp

end JobChannel.Controller
