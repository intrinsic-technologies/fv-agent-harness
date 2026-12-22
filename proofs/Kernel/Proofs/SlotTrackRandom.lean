import Kernel.Proofs.SlotStackRandomCalls
import Kernel.Proofs.SlotStackRip
import Kernel.Proofs.SlotTameTrack
import Kernel.Proofs.SysTransitionParkStores
import Kernel.Proofs.RegistryEmpty

namespace Kernel.Proofs.Direct.SlotModel.StackCopy
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
open Kernel.Proofs.Direct.RandomRun (Invoked)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def TimeKeep (p : Addr) : Prop :=
  SlotModel.SysTransition.ParkKeep p ∨ Registry.fileBytes p

theorem TimeKeep.region {p : Addr} (hp : TimeKeep p) :
    p.toNat < 0x222ae0 ∨ (0x62a9c6 ≤ p.toNat ∧ p.toNat < 0x62a9dc) := by
  rcases hp with park | files
  · rcases SlotModel.SysTransition.ParkKeep.nat park with h | h | ⟨q,hq,h | h⟩ | h
    · exact .inl (by omega)
    · exact .inl (by omega)
    · exact .inl (by omega)
    · exact .inl (by omega)
    · exact .inr h
  · exact .inl (Registry.file_bounds files).2

theorem TimeKeep.stack_off {p : Addr} (hs : KStack p) : ¬ TimeKeep p := by
  intro hp
  have := hp.region
  unfold KStack at hs
  omega

theorem TimeKeep.data_off {p : Addr} (lo : 0x222ae0 ≤ p.toNat) (hi : p.toNat < 0x62a9c6) :
    ¬ TimeKeep p := by
  intro hp
  have := hp.region
  omega

theorem TimeKeep.store_data {a : Addr} {k : Nat} {v : BitVec k} (lo : 0x222ae0 ≤ a.toNat)
    (hi : a.toNat + k/8 ≤ 0x62a9c6) :
    ∀ p b, (p,b) ∈ (Write.store a v).journal → ¬ TimeKeep p := by
  intro p b mem
  obtain ⟨j,hj,rfl,_⟩ := (BusMemory.entry_iff a p v b).mp mem
  apply TimeKeep.data_off <;> rw [addr_sum _ _ (by omega)] <;> omega

theorem TimeKeep.ofStack {xs : List (Addr × UInt8)} (h : InStack xs) :
    ∀ p b, (p,b) ∈ xs → ¬ TimeKeep p :=
  fun p b mem => TimeKeep.stack_off (h p b mem)

section Rules
variable {C : Prop} {D : Addr → Prop} {J : Addr → UInt8 → Prop} {n : Nat} {x : View}
  {Q : View → Prop} {pc : Addr}

theorem Track.store64Rip {d : BitVec 32} {rex : UInt8} {r : BitVec 3}
    (site : SlotModel.Site pc (Form.store64 rex r (.rip d))) (a next : Addr)
    (hd : pc+7+d.signExtend 64 = a) (hf : pc+7 = next)
    (ip : x.pc = pc) (safe : Inside Workspace a 8)
    (lo : 0x222ae0 ≤ a.toNat) (hi : a.toNat + 8 ≤ 0x62a9c6) (tm : Tame pc (Form.store64 rex r (.rip d)))
    (cont : HighCert.ATrackT C TimeKeep D J n ⟨next,x.regs,x.flags,
      memStore x.ram a (x.reg (Kernel.Proofs.Direct.Form.operandReg rex r))⟩ Q) :
    HighCert.ATrackT C TimeKeep D J (n+1) x Q := by
  refine .issue site ip ?_ (fun _ => ?_) tm fun _ => ?_
  · change Inside Workspace (x.pc+7+d.signExtend 64) 8
    rw [ip,hd]; exact safe
  · change ∀ p b, (p,b) ∈ (Write.store (x.pc+7+d.signExtend 64)
      (x.reg (Kernel.Proofs.Direct.Form.operandReg rex r))).journal → ¬ TimeKeep p
    rw [ip,hd]
    exact TimeKeep.store_data lo (by omega)
  · change HighCert.ATrackT C TimeKeep D J n ⟨x.pc+7,x.regs,x.flags,
      memStore x.ram (x.pc+7+d.signExtend 64) (x.reg (Kernel.Proofs.Direct.Form.operandReg rex r))⟩ Q
    rw [ip,hd,hf]; exact cont

theorem Track.callAt {d : BitVec 32}
    (site : SlotModel.Site pc (SlotModel.Form.call d)) (dest ret : Addr)
    (hd : pc+5+d.signExtend 64 = dest) (hf : pc+5 = ret) (low : dest.toNat < 2^30)
    (ip : x.pc = pc) (safe : Inside SlotModel.Workspace (x.sp-8) 8)
    (lo : 0x1220000 ≤ (x.sp-8).toNat) (hi : (x.sp-8).toNat + 8 ≤ 0x1240000)
    (cont : HighCert.ATrackT C TimeKeep D J n
      ⟨dest,x.put 4 (x.sp-8),x.flags,memStore x.ram (x.sp-8) ret⟩ Q) :
    HighCert.ATrackT C TimeKeep D J (n+1) x Q := by
  refine .issue site ip ⟨safe,?_⟩ (fun _ => ?_) (tame_auto site rfl mxField_rfl) fun _ => ?_
  · rw [ip,hd]; exact low
  · change ∀ p b, (p,b) ∈ (Write.store (x.sp-8) (x.pc+5)).journal → ¬ TimeKeep p
    exact TimeKeep.ofStack (InStack.store lo hi)
  · change HighCert.ATrackT C TimeKeep D J n ⟨x.pc+5+d.signExtend 64,x.put 4 (x.sp-8),x.flags,
      memStore x.ram (x.sp-8) (x.pc+5)⟩ Q
    rw [ip,hd,hf]; exact cont

theorem Track.load64Rip {d : BitVec 32} {rex : UInt8} {r : BitVec 3}
    (site : SlotModel.Site pc (Kernel.Proofs.Direct.Form.load64 rex r (.rip d))) (a next : Addr)
    (hd : pc+7+d.signExtend 64 = a) (hf : pc+7 = next)
    (ip : x.pc = pc) (safe : Inside Inputs a 8)
    (cont : HighCert.ATrackT C TimeKeep D J n ⟨next,x.put (Kernel.Proofs.Direct.Form.operandReg rex r)
      (memLoad x.ram a 64),x.flags,x.ram⟩ Q) :
    HighCert.ATrackT C TimeKeep D J (n+1) x Q := by
  refine .issue site ip ?_ (fun _ => TimeKeep.ofStack InStack.nil) (tame_second site rfl mxField_rfl)
    fun _ => ?_
  · change Inside Inputs (x.pc+7+d.signExtend 64) 8
    rw [ip,hd]; exact safe
  · change HighCert.ATrackT C TimeKeep D J n ⟨x.pc+7,x.put (Kernel.Proofs.Direct.Form.operandReg rex r)
        (memLoad x.ram (x.pc+7+d.signExtend 64) 64),x.flags,x.ram⟩ Q
    rw [ip,hd,hf]; exact cont

end Rules

local macro "t_step " site:term:max " with " "[" facts:term,* "]" : tactic => `(tactic|
  (refine HighCert.ATrackT.issue $site ?_ ?_ (fun _ => TimeKeep.ofStack InStack.nil)
     (tame_auto $site bool_true_rfl mxField_rfl) (fun _ => ?_)
   case refine_1 => first | rfl | (direct_regs [$facts,*]; done)
   all_goals try s_norm [$facts,*]))

section Calls
variable {C : Prop} {D : Addr → Prop} {J : Addr → UInt8 → Prop} {x : View}

theorem Track.RandomRun.invokeData (pc : x.pc = 0x206c35) (sp : x.regs[4] = 0x123fea0)
    (ptr : x.regs[12] = 0x123fea0) :
    HighCert.ATrackT C TimeKeep D J 5 x
      (fun y => Invoked x 0x206c4a x.regs[14] y ∧ y.regs[14] = x.regs[14]+1) := by
  apply HighCert.ATrackT.atPc pc
  t_step SlotModel.RandomRun.ip206c35 with []
  t_step SlotModel.RandomRun.ip206c38 with [sp]
  refine Track.store64Rip SlotModel.RandomRun.ip206c3b 0x629960 0x206c42 (by decide +kernel)
    (by decide) rfl ?_ (by decide) (by decide)
    (tame_second SlotModel.RandomRun.ip206c3b rfl mxField_rfl) ?_
  all_goals try direct_wide
  · slot_guard [sp]
  t_step SlotModel.RandomRun.ip206c42 with []
  refine Track.callAt SlotModel.RandomRun.ip206c45 0x2068c0 0x206c4a (by decide +kernel)
    (by decide) (by decide) rfl ?_ ?_ ?_ ?_
  all_goals try s_norm [sp]
  all_goals try (first | (slot_guard [sp]; done) | (decide; done) | (simp [sp]; done))
  apply HighCert.ATrackT.done
  refine ⟨⟨⟨rfl,?_,?_,?_,by decide⟩,?_,?_,?_,?_,?_,?_,?_⟩,?_⟩
  all_goals simp [ptr,word64_at]

theorem Track.RandomRun.invokeKey (pc : x.pc = 0x206c7b) (sp : x.regs[4] = 0x123fea0)
    (bp : x.regs[5] = 0x123ff10) :
    HighCert.ATrackT C TimeKeep D J 5 x (Invoked x 0x206c96 (memLoad x.ram 0x629960 64)) := by
  apply HighCert.ATrackT.atPc pc
  refine Track.load64Rip SlotModel.RandomRun.ip206c7b 0x629960 0x206c82 (by decide +kernel)
    (by decide) rfl ?_ ?_
  all_goals try direct_wide
  · slot_guard [sp,bp]
  t_step SlotModel.RandomRun.ip206c82 with [sp,bp]
  refine Track.store64Rip SlotModel.RandomRun.ip206c86 0x629960 0x206c8d (by decide +kernel)
    (by decide) rfl ?_ (by decide) (by decide)
    (tame_second SlotModel.RandomRun.ip206c86 rfl mxField_rfl) ?_
  all_goals try direct_wide
  · slot_guard [sp,bp]
  t_step SlotModel.RandomRun.ip206c8d with [sp,bp]
  refine Track.callAt SlotModel.RandomRun.ip206c91 0x2068c0 0x206c96 (by decide +kernel)
    (by decide) (by decide) rfl ?_ ?_ ?_ ?_
  all_goals try s_norm [sp,bp]
  all_goals try (first | (slot_guard [sp,bp]; done) | (decide; done) | (simp [sp]; done))
  apply HighCert.ATrackT.done
  refine ⟨⟨rfl,?_,?_,?_,by decide⟩,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals simp [bp,word64_at]

end Calls
end Kernel.Proofs.Direct.SlotModel.StackCopy
