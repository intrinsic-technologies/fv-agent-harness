import Kernel.Proofs.FamilyExecPreDataString

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Proofs.Direct.ProcessRun
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {m r : Ram} {phase : Bool} {z : View}
  {a e : List (List UInt8)} {s : List UInt8}

def dataSlot (m : Ram) : Addr := (vecCount m).setWidth 64 <<< 3 + 0x211b20#64

def dataStores (phase : Bool) (z : View) : Ram :=
  let len := memLoad z.ram 0x210b18 64
  let slots := memStore z.ram (dataSlot z.ram) len
  let sizes := memStore slots 0x210b18 (z.regs[0] + len + 1)
  let count : Addr := if phase then 0x210b14 else 0x210b10
  memStore sizes count (memLoad sizes count 32 + 1)

theorem dataStores_frame (phase : Bool) (z : View) (room : (vecCount z.ram).toNat ≤ 31) :
    Frame (prefixBytes (vecCount z.ram).toNat 0x1000) z.ram (dataStores phase z) := by
  have idx : (dataSlot z.ram).toNat = (vecCount z.ram).toNat * 8 + 0x211b20 :=
    stroff_val _ room
  have c : (if phase then (0x210b14 : Addr) else 0x210b10).toNat ≤ 0x210b14 := by
    cases phase <;> decide
  unfold dataStores
  refine Frame.afterWrite _ _ _ (Frame.afterWrite _ _ _ (Frame.afterWrite _ _ _ (Frame.refl _)
    ?_ ?_) ?_ ?_) ?_ ?_
  · omega
  · intro p hp lo hi
    rcases hp with hp | hp <;> unfold Window at hp <;> omega
  · decide
  · intro p hp lo hi
    simp only [BitVec.reduceToNat] at lo hi
    rcases hp with hp | hp <;> unfold Window at hp <;> omega
  · omega
  · intro p hp lo hi
    rcases hp with hp | hp <;> unfold Window at hp <;> omega

theorem dataStores_load (phase : Bool) (z : View) (room : (vecCount z.ram).toNat ≤ 31) :
    memLoad (dataStores phase z) 0x210b10 32 =
      (if phase then memLoad z.ram 0x210b10 32 else memLoad z.ram 0x210b10 32 + 1) ∧
    memLoad (dataStores phase z) 0x210b14 32 =
      (if phase then memLoad z.ram 0x210b14 32 + 1 else memLoad z.ram 0x210b14 32) ∧
    memLoad (dataStores phase z) 0x210b18 64 = z.regs[0] + memLoad z.ram 0x210b18 64 + 1 ∧
    memLoad (dataStores phase z) (dataSlot z.ram) 64 = memLoad z.ram 0x210b18 64 := by
  have idx : (dataSlot z.ram).toNat = (vecCount z.ram).toNat * 8 + 0x211b20 :=
    stroff_val _ room
  cases phase <;>
    simp (disch := first | decide +kernel | (unfold Separate; simp only [BitVec.reduceToNat]; omega))
      [dataStores,read_back,read_past]

theorem Vectors.countNat (v : Vectors m a e) :
    (vecCount m).toNat = (a ++ e).length := by
  have sm := v.small
  unfold vecCount
  rw [v.argc,v.envc,BitVec.toNat_add,List.length_append]
  simp only [BitVec.toNat_ofNat]
  omega

theorem Vectors.slot (v : Vectors m a e) (room : (vecCount m).toNat ≤ 31) :
    dataSlot m = 0x211b20 + BitVec.ofNat 64 (8*(a ++ e).length) := by
  apply BitVec.eq_of_toNat_eq
  unfold dataSlot
  have ct := v.countNat
  rw [stroff_val _ room,addr_sum _ _ (by simp only [BitVec.reduceToNat]; omega)]
  simp only [BitVec.reduceToNat]
  omega

theorem StringAt.retain {start count : Nat} (h : StringAt m start s)
    (fit : start + (s.length+1) ≤ 0x1000) (fr : Frame (prefixBytes count 0x1000) m r) :
    StringAt r start s := by
  have same (j : Nat) (le : j ≤ s.length) :
      let p := 0x210b20 + BitVec.ofNat 64 (start+j)
      peek r p = peek m p := by
    apply fr
    right
    unfold Window
    rw [addr_sum _ _ (by simp only [BitVec.reduceToNat]; omega)]
    simp only [BitVec.reduceToNat]
    omega
  refine ⟨?_,(same _ (Nat.le_refl _)).trans h.2⟩
  intro j c hit
  have hj := (List.getElem?_eq_some_iff.mp hit).choose
  exact ⟨(h.1 j c hit).1,(same j (by omega)).trans (h.1 j c hit).2⟩

theorem PendingData.next (d : PendingData phase z) (room : (vecCount z.ram).toNat ≤ 31) :
    LoopData phase (dataStores phase z) := by
  obtain ⟨a,e,s,v,mode,str,fit,ax⟩ := d
  have ct := v.countNat
  have small : (a ++ e).length ≤ 32 := by omega
  have fr := dataStores_frame phase z room
  rw [ct] at fr
  have old := v.strings.retain small v.fits (fr.mono fun _ hp => by
    rcases hp with hp | hp
    · exact .inl hp
    · have := v.fits
      exact .inr ⟨hp.1,by have := hp.2; omega⟩)
  obtain ⟨argc,envc,len,off⟩ := dataStores_load phase z room
  rw [v.slot room,v.len] at off
  have strings := old.snoc off (str.retain fit fr)
  have total : memLoad (dataStores phase z) 0x210b18 64 =
      BitVec.ofNat 64 (strOffset ((a ++ e) ++ [s]) ((a ++ e) ++ [s]).length) := by
    rw [len,ax,v.len,strOffset_snoc]
    unfold bump
    rw [BitVec.add_comm (BitVec.ofNat 64 s.length),BitVec.add_assoc,BitVec.ofNat_add,
      BitVec.ofNat_add,show (1 : Addr) = BitVec.ofNat 64 1 by decide]
  have fits : strOffset ((a ++ e) ++ [s]) ((a ++ e) ++ [s]).length ≤ 0x1000 := by
    rw [strOffset_snoc]
    exact fit
  rw [v.argc] at argc
  rw [v.envc] at envc
  rw [List.length_append] at ct
  cases phase with
  | false =>
    have emp := mode rfl
    subst e
    simp only [List.append_nil] at strings total fits
    refine ⟨a ++ [s],[],⟨?_,envc,?_,?_,?_,?_⟩,fun _ => rfl⟩
    · rw [List.length_append,BitVec.ofNat_add]
      exact argc
    · rw [List.append_nil]; exact total
    · simp only [List.length_append,List.length_cons,List.length_nil]; omega
    · rw [List.append_nil]; exact fits
    · rw [List.append_nil]; exact strings
  | true =>
    rw [List.append_assoc] at strings total fits
    refine ⟨a,e ++ [s],⟨argc,?_,total,?_,fits,strings⟩,by simp⟩
    · rw [List.length_append,BitVec.ofNat_add]
      exact envc
    · simp only [List.length_append,List.length_cons,List.length_nil]; omega

end Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
