import Kernel.Proofs.ProcessRunExitTicks

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessExit
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.ProcessRun (Regs entryAddr)
open Direct.LoaderBoundary (AvoidCert)
open Kernel.Proofs.Direct.SlotModel.SysTransition (Origin IssuedCall PidStep)
open Kernel.Proofs.Direct.SlotModel.SysTransition.History (stamp sameMx)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

omit [Kernel.Proofs.NetworkConfig] in
theorem exit_enter_keeps (rs : Regs) (fl : Addr) (m : Ram) (sp : rs[4] = 0x123ff18) :
    SysTransition.History.Safe.Proof 5 ⟨0x201d60,rs,fl,m⟩
      (fun y => y.pc = 0x200f70 ∧ y.regs[4] = 0x123ff08 ∧ KeepsRegs [4,5,6] rs y.regs ∧
        y.ram = exitStack rs m) := by
  slot_avoid_step (stamp _ _ SlotModel.ProcessExit.ip201d60 rfl sameMx) with [sp]
  · slot_guard [sp]
  · exact SysTransition.History.LoaderBoundary.protectedConst (by decide) (by decide) (by decide)
  slot_avoid_step (stamp _ _ SlotModel.ProcessExit.ip201d61 rfl sameMx) with [sp]
  slot_avoid_step (stamp _ _ SlotModel.ProcessExit.ip201d64 rfl sameMx) with
    [sp,Direct.PrepPci.shl32]
  slot_avoid_step (stamp _ _ SlotModel.ProcessExit.ip201d67 rfl sameMx) with
    [sp,Direct.ProcRecovery.movzx16]
  refine AvoidCert.call (stamp _ _ SlotModel.ProcessExit.ip201d6a rfl sameMx) 0x200f70 0x201d6f
    (by decide +kernel) (by decide) (by decide) rfl ?_ ?_ ?_
  all_goals try direct_normalize
  · slot_guard [sp]
  · exact SysTransition.History.LoaderBoundary.protectedConst (by decide) (by decide) (by decide)
  apply AvoidCert.done
  refine ⟨rfl,?_,?_,?_⟩
  · simp
  · intro t ht keep
    simp at keep
    simp [Ne.symm keep.1,Ne.symm keep.2.1,Ne.symm keep.2.2]
  · simp [exitStack]

structure ExitDispatch (i : Fin 16) (z : View) : Prop where
  bx : z.regs[3] = Direct.Schedule.stackTF
  stride : z.regs[15] = SlotModel.Schedule.stride i
  back : memLoad z.ram 0x123ff18 64 = 0x200cae
  outer : memLoad z.ram 0x123ff48 64 = 0x2070b2

variable {j : Nat} {s : TraceStates} {i : Fin 16} {ip : Addr} {x : View}

theorem exit_call_full (o : Origin s j i ip x) (nr : regRax (s j).cpu = 25) :
    SysTransition.History.Safe.Proof 188 x (fun z => ExitCall i x z ∧ ExitDispatch i z) := by
  apply AvoidCert.bind (k := 5) (exit_route o nr)
  intro u h
  obtain ⟨target,_,y,f,keep,mem⟩ := h
  have sp := (keep 4 (by decide) (by decide)).trans f.spAt
  have arg := (keep 7 (by decide) (by decide)).trans f.proc
  have back : memLoad u.ram 0x123ff18 64 = 0x200cae := by
    rw [mem,← f.spAt]
    exact f.toCaller.returnWord
  have outer : memLoad u.ram 0x123ff48 64 = 0x2070b2 := by
    rw [mem]
    exact f.afterPush.ret.read
  apply AvoidCert.atPc target
  apply AvoidCert.weaken (exit_enter_keeps _ _ _ sp)
  rintro z ⟨pc,zsp,zkeep,ram⟩
  have fr := exitStack_frame u.regs u.ram
  have back' : memLoad z.ram 0x123ff18 64 = 0x200cae := by
    rw [ram]
    refine (fr.load (a := 0x123ff18) (n := 64) ?_).trans back
    unfold Inside Window
    simp only [BitVec.reduceToNat]
    exact ⟨by decide,by decide,fun _ _ _ => by omega⟩
  have outer' : memLoad z.ram 0x123ff48 64 = 0x2070b2 := by
    rw [ram]
    refine (fr.load (a := 0x123ff48) (n := 64) ?_).trans outer
    unfold Inside Window
    simp only [BitVec.reduceToNat]
    exact ⟨by decide,by decide,fun _ _ _ => by omega⟩
  refine ⟨⟨pc,zsp,(zkeep 7 (by decide) (by decide)).trans arg,
    by rw [ram]; exact exitStack_ret _ _,?_⟩,
    ⟨(zkeep 3 (by decide) (by decide)).trans ((keep 3 (by decide) (by decide)).trans f.bx),
     (zkeep 15 (by decide) (by decide)).trans ((keep 15 (by decide) (by decide)).trans f.stride),
     back',outer'⟩⟩
  rw [← ram,mem] at fr
  exact fun p hp => (fr p hp.2).trans (f.afterPush.frame p hp.1)

omit [Kernel.Proofs.NetworkConfig] in
theorem wordInside {a : Addr} (lo : 0x1220000 ≤ a.toNat) (hi : a.toNat + 8 ≤ 0x1240000) :
    Inside Inputs a 8 :=
  ⟨by omega,by omega,fun _ l h => SlotModel.Workspace.input (.inr (.inl
    ⟨Nat.le_trans lo l,Nat.lt_of_lt_of_le h hi⟩))⟩

section
variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState} {n : Nat}

theorem exit_history_full (h : IssuedCall w e sig b j i n ip)
    (nr : regRax (traceWith e sig b j).cpu = 25) :
    ∃ cost, (cost = 188 ∨ cost = 201) ∧
      Resume.PlanCost e sig (PidStep w e sig) cost (j+1) (traceWith e sig b (j+1))
        (fun l d => AtExit w e sig b j n i ip l d ∧ ExitDispatch i (view d)) := by
  obtain ⟨cost,sz,first⟩ := h.entryControl
  refine ⟨cost+188,by omega,?_⟩
  apply (first.history.map (Q := PidStep w e sig) (fun _ _ _ _ _ hit => .inl hit)).bind
  rintro k a ⟨pre,lo,src⟩
  have plan := SysTransition.History.follow (k := k) (sig := sig) h.env src.selected
    (exit_call_full src.origin nr) (.refl _)
  apply (plan.history.map (Q := PidStep w e sig) (fun _ _ _ _ _ hit => .inr hit)).weaken
  rintro l d ⟨path,hi,sel,_,_,v,⟨out,disp⟩,mt⟩
  obtain ⟨cov,eq,_⟩ := path.traced src.state src.covered
  have regs : (view d).regs = v.regs := mt.regs
  refine ⟨⟨h,cov,eq,?_,by omega,sel,SysTransition.History.Step.conditions path src.conditions
    sel.ready sel.kernel,mt.pc.trans out.pc,?_,?_,?_,?_⟩,?_,?_,?_,?_⟩
  · exact (pre.map (Q := PidStep w e sig) (fun _ _ _ _ _ hit => .inl hit)).trans
      (path.map fun _ _ _ _ _ hit => .inr hit)
  · change (view d).regs[4] = _
    rw [regs]
    exact out.sp
  · change (view d).regs[7] = _
    rw [regs]
    exact out.arg
  · exact (mt.mem.load stackInside).trans out.ret
  · intro p hp
    exact (mt.mem p hp.2).trans ((out.frame p hp.1).trans (src.frame p hp.2))
  · rw [regs]
    exact disp.bx
  · rw [regs]
    exact disp.stride
  · exact (mt.mem.load (wordInside (by decide) (by decide))).trans disp.back
  · exact (mt.mem.load (wordInside (by decide) (by decide))).trans disp.outer
end

end Kernel.Proofs.Direct.SlotModel.ProcessExit
