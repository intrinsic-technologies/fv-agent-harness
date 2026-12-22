import Harness.Proofs.ServiceDecodeDocEntry
set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000
namespace JobChannel.HTTPS.Agent.ServiceElf.Decode
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open _root_.JobChannel.Harness
open ToolsArgs (slotSP savedMemory libSpill writePrefix)
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
  {s t u v : X86.State σ} {m m' : σ} {i j k a stop pc : Nat} {x : Word}
  {raw buf bs xs ys : Bytes} {chunks : List Bytes}

variable {P Q : Nat → Prop} {c : Region} {ancestor : X86.State σ} {n l : Nat}
open _root_.JobChannel.Harness.Tools (ws whitespace)
variable {b z : UInt8} {tail left rest : Bytes} {bits : Nat} {y : Word}

namespace Doc

namespace Atom

def wordAt (b : UInt8) := if b = 110 then 0x27280 else if b = 116 then 0x2745a else 0x27006
def wordTag (b : UInt8) := if b = 110 then 4 else if b = 116 then 8 else 7
def wordBytes (b : UInt8) : Bytes :=
  if b = 110 then [110,117,108,108] else
  if b = 116 then [116,114,117,101] else [102,97,108,115,101]

def letters : Bytes → Bytes → Option Bytes
  | [], xs => some xs
  | _::_, [] => none
  | b::bs, x::xs => if b = x then letters bs xs else none

structure WordAt (a : Nat) (bs : Bytes) : Prop where
  pin : RoSlice a (bs ++ [0])
  ok : ∀ b ∈ bs, b ≠ 0 ∧ b < 128

omit [Bindings] in
theorem wordPin (b : UInt8) : WordAt (wordAt b) (wordBytes b) := by
  unfold wordAt wordBytes
  split
  · constructor <;> decide +kernel
  split <;> constructor <;> decide +kernel

omit [Bindings] in
theorem WordAt.more (h : WordAt a (b::bs)) : WordAt (a+1) bs := by
  obtain ⟨lo,hi,pin⟩ := h.pin
  rw [List.cons_append,List.length_cons] at hi
  refine ⟨⟨by omega,by omega,?_⟩,fun c mem => h.ok c (List.mem_cons_of_mem _ mem)⟩
  intro r
  have eq := pin ⟨r.val+1,by simpa only [List.cons_append,List.length_cons,
    Nat.add_lt_add_iff_right] using r.isLt⟩
  have bound : r.val+1 < (b::(bs ++ [0])).length := Nat.succ_lt_succ r.isLt
  change atOffset (0x1000+(a+(r.val+1))) = (b::(bs ++ [0]))[r.val+1] at eq
  rw [List.getElem_cons_succ] at eq
  rw [show a+1+r.val = a+(r.val+1) by omega]
  exact eq

omit [Bindings] in
theorem pcNext (a : Nat) : pcAt a + 1 = pcAt (a+1) := by
  rw [pcAt,pcAt,BitVec.ofNat_add,BitVec.add_assoc]; rfl

omit [Bindings] in
theorem charCmp : ∀ b : UInt8, b < 128 →
    b.toBitVec.signExtend 32 = b.toBitVec.setWidth 32 := by decide +kernel

omit [Bindings] in
theorem charNe (n : b ≠ 0) : (b.toBitVec == 0) = false :=
  beq_eq_false_iff_ne.mpr (fun h => n (UInt8.toBitVec_inj.mp h))

theorem character (ro : Constants t.external) (pin : RoSlice a (b::bs))
    (ptr : gpr t 2 = pcAt a) :
    DataReadable t (gpr t 2 + 0) 1 ∧ memLoad t.external (gpr t 2 + 0) 8 = b.toBitVec := by
  have src := resident8 (ro.data pin) 0 (by simp)
  rw [bump_zero,List.getElem_cons_zero] at src
  rw [ptr,show pcAt a + 0 = pcAt a from BitVec.add_zero _]
  obtain ⟨lo,hi,_⟩ := pin
  rw [List.length_cons] at hi
  have := constantAddr (i := a) (by omega)
  exact ⟨ro.readable t rfl _ _ (by omega) (by omega),src⟩

end Atom
end Doc
end JobChannel.HTTPS.Agent.ServiceElf.Decode
