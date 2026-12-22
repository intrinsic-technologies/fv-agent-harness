import Harness.Proofs.ProcessHighDeliverProtectedSpec
import Harness.Proofs.HighAdmitProtectedLib

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.History.Machine
namespace ProtectedFinishProof
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open ToolsArgs (Returned LibLayout libSpill)
open ServiceElf.Ops ServiceElf.Ulib
open ServiceElf.Transport (ProtectedWalk SafeReturn protectedLibEnterAbove protectedLibLeave)

variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u origin : X86.State σ}

private theorem setup (h : PrivateCursor finishedCode origin s 0x2f49) :
    ∃ t, PrivateCursor finishedCode origin t 0x2f4c ∧
      gpr t = setReg (gpr s) 5 (gpr s 4) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2f49 h.wide) h 0x2f4c (op2f49 h.wide).step (op2f49 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 5) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 5,.rip]; simp; exact ne) rfl

private theorem clear (h : PrivateCursor finishedCode origin s 0x2f4c) :
    ∃ t, PrivateCursor finishedCode origin t 0x2f4e ∧ gpr t = setReg (gpr s) 0 0 := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2f4c h.wide) h 0x2f4e (op2f4c h.wide).step (op2f4c h.wide).writes
    h.rip rfl rfl rfl rfl
  have eq : gpr t = setReg (gpr s) 0 ((dword s 0 ^^^ dword s 0).setWidth 64) := by
    refine written (t := t) (s := s) (d := 0) e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl
  rw [BitVec.xor_self] at eq
  exact ⟨t,go,eq⟩

private theorem readState [DataModel σ] (h : PrivateCursor finishedCode origin s 0x2f4e)
    (rd : DataReadable s statePtr 4) :
    ∃ t, PrivateCursor finishedCode origin t 0x2f55 ∧ gpr t = gpr s ∧
      cond t 4 = (memLoad s.external statePtr 32 == 3) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2f4e h.wide) h 0x2f55 (op2f4e h.wide).step (op2f4e h.wide).writes
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (memLoad s.external statePtr 32) 3 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF]

private theorem emit (h : PrivateCursor finishedCode origin s 0x2f55) :
    ∃ t, PrivateCursor finishedCode origin t 0x2f58 ∧
      gpr t = setReg (gpr s) 0 (mergeGPR 8 (if cond s 4 then 1 else 0) (gpr s 0)) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2f55 h.wide) h 0x2f58 (op2f55 h.wide).step (op2f55 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 0) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

variable [DataModel σ] [StackModel σ] [Separate σ]

theorem walk (start : Binary.Site finishedCode s 0x2f48) (l : LibLayout finishedCode s)
    (stack : statePtr.toNat + 4 ≤ (pushAddr s).toNat)
    (rd : DataReadable s statePtr 4) (history : History.State)
    (st : memLoad s.external statePtr 32 = history.mode.word) (safe : SafeReturn (stackTop s))
    (above : Launch.Machine.srcEnd ≤ (pushAddr s).toNat) (away : PrivatePC (stackTop s)) :
    ∃ t, Returned finishedCode s t (libSpill s) (if finished history then 1 else 0) ∧ ProtectedWalk s t := by
  obtain ⟨a,ha,_⟩ := protectedLibEnterAbove above start l 0x2f49 0x2f4c (fun p => setup p) rfl rfl rfl
  obtain ⟨b,pb,gb⟩ := clear (PrivateCursor.start ha.toSite)
  have ch := Binary.store (s := s) (t := b) (x := pushAddr s) (v := gpr s 5)
    (pb.mem.trans ha.mem) (Nat.le_trans l.room.low MemoryLayout.limit_le)
  have state : memLoad b.external statePtr 32 = history.mode.word := by
    rw [← st]
    apply memLoad_congr
    intro i lt
    unfold memByte
    rw [ch.other]
    left
    rw [BitVec.toNat_add_of_lt] <;> simp only [BitVec.toNat_ofNat] <;> omega
  obtain ⟨c,pc,gc,fc⟩ := readState pb (ch.read rd)
  obtain ⟨d,pd,gd⟩ := emit pc
  have end_ := ha.scratch pd (by
    intro r nr _ _ _ _
    rw [gd,gc,gb]
    simp only [setReg,ite_eq_right nr])
  obtain ⟨t,ret,path⟩ := protectedLibLeave away safe end_ l.toLibMemory 0x2f59 rfl rfl rfl rfl rfl
  have value : gpr d 0 = if finished history then 1 else 0 := by
    rw [gd,fc,state,gc,gb,finished]
    change mergeGPR 8 (if (history.mode.word == 3) then 1 else 0) 0 = _
    cases history.mode <;> simp [Mode.word,mergeGPR] <;> decide +kernel
  rw [value] at ret
  exact ⟨t,ret,path⟩

end ProtectedFinishProof

open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

theorem protectedFinished : ProtectedFinished := by
  intro s site frame stack read book mode ra above
  exact ProtectedFinishProof.walk site frame stack read book mode (by rw [ra]; decide)
    above (by rw [ra]; decide)

end JobChannel.HTTPS.Agent.ServiceElf.History.Machine
