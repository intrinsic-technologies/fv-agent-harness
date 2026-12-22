import Kernel.Proofs.ProcessPipeVectorRowsStack
import Kernel.Proofs.ProcessPipeVectorLoop

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.VectorIO.Wide
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.ProcessPipeVector.Rows (Scalar Read Checks CheckedRows)
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1600000

def InnerRead (want : Bool) : Prop :=
  ∀ {w e sig C i s ret a} {x : View} {j : Nat}, EnvValid c6iMetalLayout e → HighCert.Ready w e a →
    Trap.Segments a → (C → i ≠ 0) → SysRead.Caller s ret (view a) → SysRead.Stack s →
    SysRead.Resident a.cpu.external i → SysRead.Files w a.cpu.external →
    (view a).regs[7] = Transport.proc KernelLinkMap.pinned i → ret ≠ 0x202520 →
    Direct.SysTransition.kernelCode a.cpu.CS → Direct.FsRun.SameChannels x.ram (view a).ram →
    (view a).regs[6] = x.regs[6] →
    ∃ n, 0 < n ∧ Resume.PlanCost e sig
      (Checks want w e sig C (UserCopy.Bulk.slotStores true i) i x false j a) n j a
      (fun _ c => HighCert.TrapResult NoDev w e a (SysRead.Post i s ret (view a)) c ∧
        Direct.SysTransition.kernelCode c.cpu.CS)

omit [Kernel.Proofs.NetworkConfig] in
theorem selectedBack {i p : Fin 16} {x y : View} (ch : FsRun.SameChannels x.ram y.ram)
    (fd : y.regs[6] = x.regs[6]) (sel : ChildVector.selected16 y.ram i y.regs[6] p false) :
    ChildVector.selected16 x.ram i x.regs[6] p false := by
  obtain ⟨d,q,num,slot,tag,obj⟩ := sel
  refine ⟨d,q,fd.symm.trans num,?_,?_,?_⟩
  · rw [FsRun.slot_read,FsRun.fd_low,ch.fd,← FsRun.fd_low,← FsRun.slot_read]
    exact slot
  · apply BitVec.eq_of_toNat_eq
    rw [(ProcessPipeCall.fields x.ram q).1,ch.kind q,← (ProcessPipeCall.fields y.ram q).1,tag]
  · rw [(ProcessPipeCall.fields x.ram q).2,ch.obj q,← (ProcessPipeCall.fields y.ram q).2,obj]

theorem innerOf {want : Bool} (scalar : Scalar want) : InnerRead want := by
  intro w e sig C i s ret a x j he ready seg ci call stack ctx files arg hr kc ch fd
  obtain ⟨n,pos,plan⟩ := scalar (sig := sig) (j := j) he ready seg ci call stack ctx files arg hr kc
  refine ⟨n,pos,plan.map ?_⟩
  intro t y z o _ hit
  cases want
  · exact hit
  change CheckedRows w e sig C _ j a t y z o ∧ ChildVector.ReadSource i (view a) t y z o at hit
  refine ⟨hit.1,?_⟩
  intro s h₁ h₂ p changed
  obtain ⟨lt,sel⟩ := hit.2 s h₁ h₂ p changed
  exact ⟨lt,selectedBack ch fd sel⟩

open Lean Meta Elab Command in
run_cmd do
  let dst := `Kernel.Proofs.Direct.SlotModel.VectorIO.Wide
  let plans := [``Attributed.startPlanS,``Attributed.callPlanS,``Attributed.innerPlanS,
    ``Attributed.postPlanS,``Attributed.exitPlanS,``Attributed.invalidPlanS,``Attributed.roundPlanS,
    ``Attributed.loopPlanS,``Attributed.afterCopyS,``Attributed.readvTrapPlanS].map
    fun n => (n,dst ++ n.getString!.toName)
  let direct := [(``VectorIO.startTrack,``Wide.startTrack),(``SysTransition.ParkKeep,``ChildKeep.ParkKeep)]
  let configured := [(``ProcessPipeVector.CheckAt,``Checks),(``Attributed.InnerRead,``Wide.InnerRead)]
  let params := [(``Attributed.checkFor,``Wide.checkFor),(``Attributed.bindSegments,``Wide.bindSegments),
    (``Attributed.trackPlanK,``Wide.trackPlanK),(``Attributed.stackPlanK,``Wide.stackPlanK)] ++ plans
  for (src,name) in plans do
    let some (.thmInfo d) := (← getEnv).find? src | throwError "Missing readv segment {src}"
    liftTermElabM <| withLocalDeclD `want (mkConst ``Bool) fun want => do
      let swap := fun (e : Expr) => e.replace fun term =>
        match term with
        | .app (.const n us) cfg =>
          (configured.find? fun p => p.1 == n).map fun p => mkApp2 (.const p.2 us) cfg want
        | .const n us =>
          if let some (_,m) := direct.find? (fun p => p.1 == n) then some (.const m us)
          else (params.find? fun p => p.1 == n).map fun p => mkApp (.const p.2 us) want
        | _ => none
      let type ← mkForallFVars #[want] (swap d.type)
      let value ← mkLambdaFVars #[want] (swap d.value)
      addDecl (.thmDecl { name, type, value, levelParams := d.levelParams })

theorem read {want : Bool} (body : Scalar want) : Read want := by
  intro w e sig C i s ret j a he h env ci ready seg fs pool kc
  exact Wide.readvTrapPlanS want (innerOf body) he h env ci ready seg fs pool kc

end Kernel.Proofs.Direct.SlotModel.VectorIO.Wide

namespace Kernel.Proofs.Direct.ProcessPipeVector.Rows
set_option autoImplicit false
set_option maxRecDepth 8192

theorem journal (runs : Read true) : ReadPlan := by
  intro w e sig C i s ret j a he call env ci ready seg tabs pool kc
  obtain ⟨n,pos,plan⟩ := runs (sig := sig) (j := j) he call env ci ready seg tabs pool kc
  refine ⟨n,pos,plan.map ?_⟩
  intro t y z o _ hit
  change CheckedRows _ _ _ _ _ _ _ t y z o ∧ ChildVector.ReadSource i (view a) t y z o at hit
  exact hit.1

theorem projections (body : Scalar true) : ReadPlan ∧ ChildVector.ReadPlan :=
  let runs : Read true := SlotModel.VectorIO.Wide.read body
  ⟨journal runs,source runs⟩

end Kernel.Proofs.Direct.ProcessPipeVector.Rows
