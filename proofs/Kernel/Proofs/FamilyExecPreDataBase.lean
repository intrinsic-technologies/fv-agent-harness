import Kernel.Proofs.FamilyExecPreLoopStep
import Kernel.Proofs.FamilyExecCommitRetain

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Proofs.Direct.ProcessRun
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {m r : Ram} {phase : Bool} {x y : View} {ss : List (List UInt8)}
  {s : List UInt8}

def LoopData (phase : Bool) (m : Ram) : Prop :=
  ∃ a e, Vectors m a e ∧ (phase = false → e = [])

theorem LoopData.args (d : LoopData phase m) : ExecArgs m := by
  obtain ⟨a,e,v,_⟩ := d
  exact ⟨a,e,v⟩

theorem LoopData.env (d : LoopData false m) : LoopData true m := by
  obtain ⟨a,e,v⟩ := d.args
  exact ⟨a,e,v,by simp⟩

theorem LoopData.frame (d : LoopData phase m) (fr : Frame (Window 0x210b10 0x1110) m r) :
    LoopData phase r := by
  obtain ⟨a,e,v,mode⟩ := d
  exact ⟨a,e,Family.execVectorsThrough v fr,mode⟩

theorem loopDataReset (m : Ram) : LoopData false (resetArgs m) := by
  refine ⟨[],[],⟨?_,?_,?_,by decide,by decide,?_⟩,fun _ => rfl⟩
  · change memLoad (resetArgs m) 0x210b10 32 = 0
    unfold resetArgs
    rw [read_past _ _ _ _ _ (by decide),read_back _ _ _ rfl (by decide)]
  · exact read_back _ _ _ rfl (by decide)
  · change memLoad (resetArgs m) 0x210b18 64 = 0
    unfold resetArgs
    rw [read_past _ _ _ _ _ (by decide),read_past _ _ _ _ _ (by decide),word64_at]
  · intro n str hit
    simp at hit

theorem loopDataStart (rs : Direct.ProcessRun.Regs) (m : Ram) :
    LoopData false (memStore (resetArgs m) 0x123fee0 rs[1]) := by
  apply (loopDataReset m).frame
  refine Frame.afterWrite _ _ _ (Frame.refl _) (by decide) ?_
  intro p hp lo hi
  simp only [BitVec.reduceToNat] at lo
  unfold Window at hp
  omega

theorem LoopData.ret (d : LoopData phase m) (v : Addr) :
    LoopData phase (memStore m 0x123fe98 v) :=
  d.frame ((ret_frame m v).mono fun _ hp => by unfold Window at hp ⊢; omega)

theorem LoopData.ptr {i : Fin 16} {va ret : Addr} (d : LoopData phase x.ram)
    (copy : Direct.UserCopy.Bulk.Result false i va 0x123fec0 8 0x123fe50 ret x y) :
    LoopData phase y.ram := by
  refine d.frame (copy.frame.mono fun p hp => ?_)
  unfold Direct.UserCopy.Bulk.scratch Direct.UserCopy.Bulk.dest Window
  simp only [Bool.false_eq_true, ↓reduceIte, BitVec.reduceSub, BitVec.reduceToNat]
  unfold Window at hp
  omega

def prefixBytes (count used : Nat) (p : Addr) : Prop :=
  Window 0x211b20 (8*count) p ∨ Window 0x210b20 used p

theorem StrBuf.retain (h : StrBuf m ss) (small : ss.length ≤ 32)
    (fits : strOffset ss ss.length ≤ 0x1000)
    (fr : Frame (prefixBytes ss.length (strOffset ss ss.length)) m r) : StrBuf r ss := by
  intro k str hit
  obtain ⟨off,bytes,nul⟩ := h k str hit
  have hk := (List.getElem?_eq_some_iff.mp hit).choose
  have fit := Family.execStringBound hit
  have pos : (0x211b20 + BitVec.ofNat 64 (8*k)).toNat = 0x211b20 + 8*k :=
    addr_sum _ _ (by simp only [BitVec.reduceToNat]; omega)
  have inside : Inside (prefixBytes ss.length (strOffset ss ss.length))
      (0x211b20 + BitVec.ofNat 64 (8*k)) 8 :=
    ⟨by omega,by omega,fun _ lo hi => .inl ⟨by omega,by omega⟩⟩
  have same (j : Nat) (le : j ≤ str.length) :
      let q := 0x210b20 + BitVec.ofNat 64 (strOffset ss k + j)
      peek r q = peek m q := by
    apply fr
    right
    unfold Window
    rw [addr_sum _ _ (by simp only [BitVec.reduceToNat]; omega)]
    simp only [BitVec.reduceToNat]
    omega
  refine ⟨(fr.load (n := 64) inside).trans off,?_,(same _ (Nat.le_refl _)).trans nul⟩
  intro j c atJ
  have hj := (List.getElem?_eq_some_iff.mp atJ).choose
  exact ⟨(bytes j c atJ).1,(same j (by omega)).trans (bytes j c atJ).2⟩

def StringAt (m : Ram) (start : Nat) (s : List UInt8) : Prop :=
  (∀ j c, s[j]? = some c →
    c ≠ 0 ∧ peek m (0x210b20 + BitVec.ofNat 64 (start+j)) = some c) ∧
  peek m (0x210b20 + BitVec.ofNat 64 (start+s.length)) = some 0

theorem strOffset_snoc (ss : List (List UInt8)) (s : List UInt8) :
    strOffset (ss ++ [s]) (ss ++ [s]).length = strOffset ss ss.length + (s.length+1) := by
  induction ss with
  | nil => simp [strOffset]
  | cons t ts ih =>
    simp [strOffset] at ih ⊢
    omega

theorem StrBuf.snoc (h : StrBuf m ss)
    (off : memLoad m (0x211b20 + BitVec.ofNat 64 (8*ss.length)) 64 =
      BitVec.ofNat 64 (strOffset ss ss.length))
    (str : StringAt m (strOffset ss ss.length) s) : StrBuf m (ss ++ [s]) := by
  intro k t hit
  have hk := (List.getElem?_eq_some_iff.mp hit).choose
  simp only [List.length_append,List.length_cons,List.length_nil] at hk
  by_cases lt : k < ss.length
  · rw [List.getElem?_append_left lt] at hit
    have eq : strOffset (ss ++ [s]) k = strOffset ss k := by
      unfold strOffset
      rw [List.take_append_of_le_length (Nat.le_of_lt lt)]
    rw [eq]
    exact h k t hit
  · have eq : k = ss.length := by omega
    subst k
    rw [List.getElem?_append_right (Nat.le_refl _),Nat.sub_self] at hit
    have st : s = t := by simpa using hit
    subst t
    have last : strOffset (ss ++ [s]) ss.length = strOffset ss ss.length := by
      unfold strOffset
      rw [List.take_append_of_le_length (Nat.le_refl _)]
    rw [last]
    exact ⟨off,str⟩

end Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
