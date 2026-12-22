import Kernel.Proofs.AssemblySliceReentry

namespace Kernel.Proofs.Direct.Assembly.Slice
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions
open Direct.Schedule (start_issue_at)
open Direct.Schedule.UserReturn (AtIret encoded)
open SlotModel.Schedule (Popped)
open scoped X86.Runtime.Syntax X86.Machine.Hardware Direct.Schedule.SlotMem

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e source : PlatformEnv} {sig : SignalSchedule}
  {b x y start : PlatformState} {k j l : Nat} {up : Bool} {ip entry sp : Addr}

private theorem freshTF (old : Addr) :
    (RunNmi.iretFlags old (SysTransition.sanitize 2)).extractLsb' 8 1 = 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have : j = 0 := by omega
  subst j
  rw [BitVec.getLsbD_extractLsb',Nat.add_zero]
  simp only [RunNmi.iretFlags,RFLAGS_Type.setTF,RFLAGS_Type.setDF,RFLAGS_Type.setOF,
    RFLAGS_Type.setNT,RFLAGS_Type.setRF,RFLAGS_Type.setAC,RFLAGS_Type.setID,
    RFLAGS_Type.setIF,RFLAGS_Type.setIOPL,RFLAGS_Type.setVIF,RFLAGS_Type.setVIP,
    getLsbD_setSlice _ _ _ _ 8 (by decide : 8 < 64)]
  rfl

variable [Kernel.Proofs.NetworkConfig]

private theorem atFreshIret {i : Fin 16} {m : Ram} {z : View}
    (env : EnvValid c6iMetalLayout e) (sel : SlotModel.Selected w e i x)
    (pop : Popped m z) (mt : Matches z (view x))
    (stack : Direct.Schedule.UserReturn.UserStack z.ram entry sp (SysTransition.sanitize 2))
    (low : entry.toNat < 2^47) :
    Resume.PlanCost e sig (Registry.PC.protect (fun _ a _ _ => a.cpu.CPL = 0)) 1 k x
      (fun _ c => c.cpu.CPL = 3 ∧ c.cpu.Debug_Single_Step_Trap_Detected = false ∧
        c.cpu.RFLAGS.extractLsb' 8 1 = 0) := by
  have pc : x.cpu.RIP = 0x2071c6 := mt.pc.trans pop.pc
  refine start_issue_at (P := fun _ a _ _ => a.cpu.CPL = 0)
    (fun p _ => p.priv.1) env sel.ready sel.kernel (pc.symm ▸ encoded.1) ?_ ?_
  · unfold Registry.PC.skip
    rw [pc]
    decide
  intro t a ha sa _ _ ma _ _ clear
  have act := AtIret.of_popped env ha sa clear pop (mt.trans ma) stack low
  exact ⟨_,_,act.serviced.exactStep,ha.core.priv,
    ⟨rfl,act.ready.run.singleStep,freshTF (raiseSignal (sig t) a).cpu.RFLAGS⟩,
    fun pending => pending⟩

theorem Landing.freshDebug (out : Landing w e sig b up j ip entry sp k x l y) :
    y.cpu.Debug_Single_Step_Trap_Detected = false ∧ y.cpu.RFLAGS.extractLsb' 8 1 = 0 := by
  have q := out.returned.queued
  obtain ⟨_,cov,atK⟩ := q.pid.index
  obtain ⟨_,_,_,_,path,change,_,before⟩ := out.returned.visit
  obtain ⟨t,a,_,_,steps,sel,restore,pop,mt,tail,_,_⟩ := before
  obtain ⟨ok,pc,sp',fl⟩ := restore.initial (change.context q.peer.context)
    q.peer.ipLow q.peer.spLow
  have stack := restore.stack ok
  rw [pc,sp',fl,← pop.ram] at stack
  have plan := atFreshIret (sig := sig) (k := t) q.pid.issued.env sel pop mt stack q.peer.ipLow
  obtain ⟨covA,atA,_⟩ := path.traced atK cov
  obtain ⟨covT,atT,_⟩ := steps.traced atA covA
  obtain ⟨_,atL,edges⟩ := tail.traced atT covT
  have user := out.user.cpu.ready.slot.user.cpl
  rw [← atL] at user
  obtain ⟨n,z,part,hi,cpl,debug⟩ := KeyHandoff.before_user plan.toPrefix atT covT
    (fun step => step.1) (earlier tail) user
  have atN := (part.traced atT covT).2.1
  have same : n = l := by
    rcases Nat.lt_or_eq_of_le hi with lt | eq
    · have kernel := (edges n (earlier part) lt).checked.priv
      rw [atN] at kernel
      have bad := kernel.symm.trans cpl
      contradiction
    · exact eq
  subst n
  rw [← atL,atN]
  exact debug

theorem Completed.freshDebug (done : Completed w e source sig b start l) :
    (traceWith e sig b l).cpu.Debug_Single_Step_Trap_Detected = false ∧
    (traceWith e sig b l).cpu.RFLAGS.extractLsb' 8 1 = 0 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,out,_⟩ := done
  obtain ⟨_,_,_,_,_,_,_,land⟩ := out
  exact land.freshDebug

end Kernel.Proofs.Direct.Assembly.Slice
