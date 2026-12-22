import Kernel.Proofs.ProcessSwitchRetryFp
import Kernel.Proofs.ProcessSwitchPeerLanding

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSwitch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Schedule.UserReturn (UserStack ExitState AtIret Entered TrapReturn handoff_exit encoded)
open SlotModel.Schedule (Restored Popped flagsRam)
open SysTransition (sanitize)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a x y : PlatformState} {i : Fin 16} {k l : Nat}
  {ip sp ret : Addr} {m : Ram} {u v : View}

private theorem iretSimdPlan (he : EnvValid c6iMetalLayout e)
    (sel : SlotModel.Trap.Selected w e i a) (state : ExitState a)
    (pop : Popped m u) (mt : Matches u (view a))
    (stack : UserStack u.ram ip sp (sanitize 2)) (lo : ip.toNat < 2^47) :
    Resume.PlanCost e sig (TrapReturn w e sig) 1 k a (fun _ y =>
      Entered i u ip sp y ∧ Simd a y) := by
  have pc : a.cpu.RIP = 0x2071c6 := mt.pc.trans pop.pc
  have no : Registry.PC.skip a := by
    unfold Registry.PC.skip
    rw [pc]
    decide
  refine SlotModel.Trap.afterPausesControl (SlotModel.Trap.handler he) sel.ready sel.memory.trap
    state.segments (pc.symm ▸ encoded.1) no
    (fun _ _ _ _ _ pause _ _ => .inl (.inl pause)) ?_
  intro j c _ path ready _ seg keep data _ matchC fr clear
  have memory := SlotModel.memoryStable sel.ready.world sel.memory fr ready.backed
  have off : c.cpu.IA32_DEBUGCTL.extractLsb' 2 1 = 0 := by rw [data.debugctl,sel.off]
  have tables : Frame BootPT.area a.cpu.external c.cpu.external :=
    matchC.ordinary.mem.mono fun _ hp => Inputs.tables hp
  have current := state.pauses seg data path
  have site := AtIret.of_exit he ready current clear pop (mt.trans matchC.ordinary) stack lo
  obtain ⟨y,o,edge,ctl,entered,_,log,carry⟩ := handoff_exit he ready current clear
    (keep.root.trans sel.root) (sel.system.transfer keep.regs) (ready.image sel.image tables)
    memory off pop (mt.trans matchC.ordinary) stack lo
  refine ⟨y,o,edge,.inr ⟨ctl,log,entered.source.slot.user.cpl⟩,
    ⟨entered,?_⟩,carry⟩
  have pre := simdSpan path fun _ step => Simd.ofVectorFp step.vectorFp
  obtain ⟨_,_,_,_,_,_,_,_,_,fp⟩ := iretEdge edge site
  exact pre.trans (.ofVectorFp fp)

private theorem iretSimdAt {P : Check}
    (he : EnvValid c6iMetalLayout e)
    (sel : SlotModel.Trap.Selected w e i a) (state : ExitState a)
    (ctx : RoleLoader.Context x.cpu.external i ip sp)
    (lo : ip.toNat < 2^47) (hi : sp.toNat < 2^47)
    (restore : Restored i ret (view x) v) (pop : Popped (flagsRam v.ram) u)
    (mt : Matches u (view a)) (path : Span e sig P k a l y)
    (priv : ∀ {j c d o}, P j c d o → c.cpu.CPL = 0) (entered : Entered i u ip sp y)
    (actual : traceWith e sig b k = a) (cov : CoveredPrefix e sig b k) :
    Simd a y := by
  obtain ⟨ok,entry,rsp,fl⟩ := restore.initial ctx lo hi
  have stack := restore.stack ok
  rw [entry,rsp,fl,← pop.ram] at stack
  have plan := iretSimdPlan (sig := sig) (k := k) he sel state pop mt stack lo
  obtain ⟨_,atY,recorded⟩ := path.traced actual cov
  have le : k ≤ l := path.fold (fun j _ => k ≤ j) (Nat.le_refl _)
    fun _ _ _ _ prev _ _ => Nat.le_succ_of_le prev
  have user : (traceWith e sig b l).cpu.CPL = 3 := by
    rw [atY]
    exact entered.source.slot.user.cpl
  obtain ⟨t,z,lower,upper,_,atZ,endAt,lanes⟩ := byUser plan
    (fun step => step.priv) actual cov le user
  rcases Nat.eq_or_lt_of_le upper with rfl | earlier
  · rw [atY] at atZ
    exact atZ.symm ▸ lanes
  have bad := priv (recorded t (by omega) earlier)
  rw [atZ,endAt.source.slot.user.cpl] at bad
  contradiction

theorem transferSimd (ctx : RoleLoader.Context x.cpu.external i ip sp)
    (he : EnvValid c6iMetalLayout e) (lo : ip.toNat < 2^47) (hi : sp.toNat < 2^47)
    (actual : traceWith e sig b k = x) (cov : CoveredPrefix e sig b k)
    (out : RunGuardCold.ReturnLog.TransferVisit w e sig i ret ip sp k x l y) :
    Simd x y := by
  obtain ⟨_,_,_,_,path,sel,restore,pop,mt,tail,land,_⟩ := out
  obtain ⟨covered,here,_⟩ := path.traced actual cov
  apply (simdSpan path fun _ step => step.simd).trans
  exact iretSimdAt he (.ofSlot sel) (.kernel sel.kernel) ctx lo hi restore pop mt tail
    (fun step => step.checked.priv) land.entered here covered

theorem trapSimd (ctx : RoleLoader.Context x.cpu.external i ip sp)
    (he : EnvValid c6iMetalLayout e) (lo : ip.toNat < 2^47) (hi : sp.toNat < 2^47)
    (actual : traceWith e sig b k = x) (cov : CoveredPrefix e sig b k)
    (state : ExitState x) (out : RunGuardCold.FreshTrapVisit w e sig i ret ip sp k x l y) :
    Simd x y := by
  obtain ⟨_,_,_,_,path,_,sel,_,data,restore,pop,mt,tail,_,entered,_⟩ := out
  obtain ⟨covered,here,_⟩ := path.traced actual cov
  have steps := path.map (Q := SlotModel.Trap.Checked w e sig) fun _ _ _ _ _ hit => hit.1.1.1
  have roles := SlotModel.Trap.Checked.stackRoles steps state.nonCode state.flatStack
  apply (simdSpan steps fun _ step => step.simd).trans
  exact iretSimdAt he sel ⟨sel.seg,data.segments state.data,roles.1,roles.2⟩ ctx lo hi
    restore pop mt.ordinary tail (fun step => step.step.priv) entered here covered

theorem savedStepSimd {o : StepObs} {fw : Addr}
    (edge : Edge e sig k x y o) (step : SlotModel.FaultDispatch.SavedStep w e sig i fw k x y o) :
    Simd x y := by
  rcases step with trap | direct | exit
  · exact trap.1.1.1.simd
  · cases direct.step with
    | pause p => exact .ofVectorFp p.vectorFp
    | sysret _ site => exact .ofVectorFp (sysretEdge edge (.inr site)).2.2.2.2
  rcases exit.1.1 with kernel | ret
  · exact kernel.simd
  cases ret with
  | pause p => exact .ofVectorFp p.vectorFp
  | sysret _ site => exact .ofVectorFp (sysretEdge edge (.inl site)).2.2.2.2

end Kernel.Proofs.Direct.ProcessSwitch
