import Kernel.Proofs.ScheduleRunParkInstallCurrent

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions

open Schedule (StartDetail)
open SlotModel.Schedule (PreparedSegments Published Locals owner current publish_owner publish_frame)
open SlotModel.SysTransition (slotNum)
open ProcessRun (fieldAddr)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option pp.structureInstances false

theorem parkRetMiss (pc : Addr) (h : (pc == 0x205b90) = false) :
    pc ≠ FsRun.lm.rxCopyEntryPc := by
  intro hit
  change pc = 0x205b90 at hit
  rw [hit] at h
  contradiction

section
open Lean Meta Elab Command

private def parkReplay (roots : List Name) : CoreM Unit := do
  let src := `Kernel.Proofs.Direct
  let dst := `Kernel.Proofs.Direct.RunGuardCold.ParkSteps
  let checked := `Kernel.Proofs.Registry.PC.Journal
  let scan := `Kernel.Proofs.Direct.RunGuardCold.ScanLog
  let missed := mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Bool) (mkConst ``Bool.false)
  let inner := fun (p : Expr) =>
    let args := p.getAppArgs
    if p.isAppOfArity ``Schedule.StartLog 4 then mkAppN (mkConst ``Schedule.StartDetail) args
    else if p.isAppOfArity ``Schedule.SaveLog 5 then mkAppN (mkConst ``Schedule.SaveCheck) args
    else p
  for name in roots do
    let env ← getEnv
    let some (.thmInfo th) := env.find? name | throwError "Missing scheduler proof {name}"
    let target := name.replacePrefix src dst
    let rename := fun (n : Name) =>
      if n == ``Schedule.Logged then ``ParkInstallTick
      else if n == ``Schedule.Logged.lift then ``ParkInstallTick.lift
      else if n == ``Schedule.Logged.span then ``ParkInstallTick.span
      else if n == ``Schedule.Logged.mxcsr then ``ParkInstallTick.mxcsr
      else if n == ``Schedule.start_block_logged then ``ParkInstallTick.start
      else if n == ``Schedule.Logged.follow then ``ParkInstallTick.followScan
      else if n == ``Schedule.start_restore_detail_logged then ``parkRestoreFp
      else if n == ``Schedule.start_switch_write_detail_logged then ``parkSetRoot
      else if n == ``Schedule.start_base_logged then ``parkSetBase
      else if n == ``Schedule.start_null_logged then ``parkSetNull
      else if n == ``Schedule.save_image_at then ``parkSaveFp
      else if checked.isPrefixOf n then n.replacePrefix checked scan
      else n.replacePrefix src dst
    let replay := fun (cfg e : Expr) => e.replace fun t =>
      if t.isAppOfArity ``Registry.PC.protect 1 then
        let p := t.appArg!
        let q := inner p
        if q == p then none
        else
          let args := p.getAppArgs
          some (mkApp4 (mkConst ``ParkInstallTick) args[0]! args[2]! args[3]! q)
      else if t.isAppOfArity ``Schedule.start_ret_at 17 then
        let args := t.getAppArgs
        let rx := mkApp2 (mkConst ``parkRetMiss) args[6]! missed
        some (mkAppN (mkConst ``parkInstallRet) ((args.set! 8 (inner args[8]!)).push rx))
      else match t with
        | .const n us =>
          let r := rename n
          if n == ``Schedule.Logged || n == ``Schedule.Logged.lift ||
              n == ``Schedule.Logged.span || n == ``Schedule.Logged.mxcsr then
            some (mkApp (mkConst r us) cfg)
          else if r != n && env.contains r then some (.const r us) else none
        | _ => none
    let (type, value) ← MetaM.run' do
      let count ← forallTelescope th.type fun xs _ => do
        for i in [0:xs.size] do
          if (← inferType xs[i]!).isConstOf ``Kernel.Proofs.NetworkConfig then return i+1
        throwError "Missing configuration in {name}"
      forallBoundedTelescope th.type (some count) fun xs body => do
        let cfg := xs.back!
        let type := replay cfg body
        if type == body then throwError "Expected a logged plan in {name}"
        return (← mkForallFVars xs type, ← mkLambdaFVars xs (replay cfg (th.value.beta xs)))
    try
      addDecl (.thmDecl { name := target, type, value, levelParams := th.levelParams })
    catch ex =>
      throwError "Checking scheduler composition {name} failed\n{ex.toMessageData}"

run_cmd liftCoreM (parkReplay [
  ``Schedule.start_fp_detail_logged,
  ``Schedule.start_switch_detail_logged,
  ``Schedule.start_nulls_logged,
  ``Schedule.start_zero_logged,
  ``Schedule.start_args_logged,
  ``Schedule.start_fs_args_logged,
  ``Schedule.start_gs_args_logged,
  ``Schedule.start_selectors_logged,
  ``Schedule.start_bases_logged,
  ``Schedule.segment_ret_logged,
  ``Schedule.start_segments_logged,
  ``SlotModel.Schedule.start_segment_call_logged])

end

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {k : Nat} {b : PlatformState} {i : Fin 16} {v : Addr}

variable [Kernel.Proofs.NetworkConfig]

theorem ParkSteps.SlotModel.Schedule.start_root_call_detail_logged (env : EnvValid c6iMetalLayout e)
    (h : SlotModel.Ready w e b) (s : SlotModel.KernelState b)
    (pc : b.cpu.RIP = 0x201f90) (sp : b.cpu.GPR[4] = 0x123ff20)
    (saved : Locals i b.cpu.GPR) (ne : current b.cpu.external ≠ (slotNum i).setWidth 32)
    (read : memLoad b.cpu.external (fieldAddr i 728) 64 = c6iMetalLayout.slotPml4 i) :
    Resume.PlanCost e sig (ParkInstallTick e sig (StartDetail w e sig)) 5 k b
      (fun _ c => SlotModel.Ready w e c ∧ SlotModel.KernelState c ∧ SlotModel.Kept b c ∧
        SlotModel.DataKept b c ∧ SlotModel.Schedule.RootCall i (view b) (view c)) := by
  have cert := parkOwnerCall (x := view b) pc sp saved ne read
  apply (ParkInstallTick.start (ParkInstallTick.follow (i := k) (SlotModel.kernelHandler env)
    h s cert (.refl _))).weaken
  rintro _ c ⟨hc,sc,keep,data,_,call,mt⟩
  exact ⟨hc,sc,keep,data,SlotModel.Schedule.root_call_view call mt⟩

theorem ParkSteps.SlotModel.Schedule.start_publish_logged (env : EnvValid c6iMetalLayout e)
    (h : SlotModel.Ready w e b) (s : SlotModel.KernelState b)
    (pc : b.cpu.RIP = 0x201fad) (sp : b.cpu.GPR[4] = 0x123ff20)
    (saved : Locals i b.cpu.GPR) (owned : owner b.cpu.external = (slotNum i).setWidth 32)
    (fs : memLoad b.cpu.external (fieldAddr i 736) 64 = v) (low : v.toNat < 2^47) :
    Resume.PlanCost e sig (ParkInstallTick e sig (StartDetail w e sig)) 18 k b
      (fun _ c => Published w e i v b c) := by
  refine (ParkSteps.SlotModel.Schedule.start_segment_call_logged
    (k := k) env h s pc sp saved fs low).bind (m := 1) ?_
  intro j a p
  have old : owner a.cpu.external = (slotNum i).setWidth 32 :=
    (p.frame.load (n := 32) publish_owner).trans owned
  apply (parkWriteCurrent (k := j) (sig := sig) env p.ready p.kernel p.pc p.sp p.saved old).weaken
  rintro _ c ⟨hc,sc,kc,dc,y,q,mt⟩
  exact ⟨hc,sc,p.kept.trans kc,dc.debugctl.trans p.debugctl,q.matched mt,
    p.frame.trans (publish_frame q mt),p.ordinary.transfer dc.ds dc.es dc.fs dc.gs,
    by rw [dc.fs]; exact p.fs,by rw [dc.gs]; exact p.gs⟩

open Lean Meta Elab Command in
run_cmd liftCoreM (parkReplay [
  ``SlotModel.Schedule.start_owner_logged,
  ``SlotModel.Schedule.finish_load_logged,
  ``SlotModel.Schedule.install_slot_logged,
  ``SlotModel.Schedule.save_pair_logged,
  ``SlotModel.Schedule.save_to_peer,
  ``SlotModel.Schedule.prepare_peer,
  ``SlotModel.Schedule.peer_from_pick,
  ``SlotModel.Selected.followLogged,
  ``SlotModel.Schedule.keep_owner,
  ``SlotModel.Schedule.load_unowned,
  ``SlotModel.Schedule.IdleChosen.keep_owner,
  ``SlotModel.Schedule.IdleChosen.load_unowned,
  ``SlotModel.Schedule.IdleChosen.prepare_peer,
  ``SlotModel.Schedule.IdleChosen.peer_from_pick])

end Kernel.Proofs.Direct.RunGuardCold
