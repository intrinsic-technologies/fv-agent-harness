import Kernel.Proofs.UserCopyNoPlan
import Kernel.Proofs.UserFaultLeafReturnPlans
import Kernel.Proofs.UserFaultLeafInstallCurrent

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.Trap
open Kernel.Proofs.Direct.CopyGuard (NoEntry WithNoEntry)
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Nat}
variable {b : PlatformState}

theorem afterCheckedPauses {P : Check} {R : Resume.Post} (handler : Handler w e sig)
    (h : Ready w e b) (back : UserRun.TrapBacked b.cpu.external) (seg : Segments b)
    (text : inText b.cpu.RIP) (no : Registry.PC.skip b) (away : NoEntry b.cpu.RIP)
    (check : ∀ k a c o, Edge e sig k a c o → Interruption w e sig k a c o → RunControl a →
      Registry.PC.skip a → a.cpu.RIP ≠ FsRun.lm.rxCopyEntryPc → P k a c o)
    (step : ∀ {k a}, i ≤ k → Span e sig (Interruption w e sig) i b k a →
      Ready w e a → UserRun.TrapBacked a.cpu.external → Segments a → Kept b a → DataKept b a →
      Caches b a → Matches (view b) (view a) →
      Frame (Resume.StableByte w) b.cpu.external a.cpu.external →
      ¬ Resume.Pending (raiseSignal (sig k) a) →
      ∃ c o, Edge e sig k a c o ∧ P k a c o ∧ R (k+1) c ∧ Resume.Carries sig k a c) :
    Resume.PlanCost e sig (WithNoEntry P) 1 i b R := by
  refine Live.single (G := Resume.Eligible sig)
    (I := fun k a => Span e sig (Interruption w e sig) i b k a ∧ Ready w e a ∧
        UserRun.TrapBacked a.cpu.external ∧ Segments a ∧ Kept b a ∧ DataKept b a ∧ Caches b a ∧
        Matches (view b) (view a) ∧ Frame (Resume.StableByte w) b.cpu.external a.cpu.external)
    ⟨.zero _ _,h,back,seg,.refl _,.refl _,.refl _,.refl _,.refl _⟩ ?_ ?_
  · rintro k a le _ ⟨path,ha,ba,sa,kept,data,cache,mt,hf⟩ blocked
    have raised := ha.raise (sig k)
    obtain ⟨c,o,edge,tick,post,carry⟩ := step le path ha ba sa kept data cache mt hf
      (fun p => blocked ⟨p,raised.free,raised.run.movss⟩)
    have ip : a.cpu.RIP = b.cpu.RIP := mt.pc
    exact ⟨c,o,edge,⟨tick,ip.symm ▸ away⟩,post,carry⟩
  · rintro k a _ _ ⟨path,ha,ba,sa,kept,data,cache,mt,hf⟩ go
    have ip : a.cpu.RIP = b.cpu.RIP := mt.pc
    obtain ⟨_,d,c,o,r,p⟩ := handler ha sa (ip.symm ▸ text) go
    have noA : Registry.PC.skip a := by
      unfold Registry.PC.skip at no ⊢
      rw [ip]
      exact no
    have noD : Registry.PC.skip d := by
      unfold Registry.PC.skip
      rw [p.trip.delivery.rip]
      decide
    have awayA : NoEntry a.cpu.RIP := by
      rw [ip]
      exact away
    have awayD : NoEntry d.cpu.RIP := by
      unfold NoEntry
      rw [p.trip.delivery.rip]
      decide
    have det : Resume.Detour e sig (WithNoEntry P) k a (k+2) c :=
      p.trip.detour
        ⟨check _ _ _ _ p.trip.enter (.enter p) ⟨fun _ => ip.symm ▸ text,ha.masked⟩ noA awayA.1,awayA⟩
        ⟨check _ _ _ _ p.trip.leave (.leave p) (FaultDispatch.Journal.mid p) noD awayD.1,awayD⟩
    exact ⟨_,c,det,⟨path.trans p.detour.span,p.ready,p.backing ba,p.segments,
      kept.trans p.kept,data.trans p.data,cache.trans p.caches,mt.trans p.matchesView,
      hf.trans p.trip.restore.frame⟩,p.consumes⟩

end Kernel.Proofs.Direct.SlotModel.Trap

namespace Kernel.Proofs.Direct.SlotModel.FaultDispatch
open Kernel.Proofs.Direct.CopyGuard (NoEntry WithNoEntry)
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.Schedule (StartDetail StartCheck)
open Kernel.Proofs.Direct.SlotModel.Schedule (LoadSite)
open Registry.PC.Journal (kept kept_input)
open Kernel.Proofs.Direct.UserRun (TableFrame UserMemory)
open NetRun.DenialVisit (PassiveBytes)
open Direct.LoaderBoundary (Avoids)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k j : Nat}
  {b c x : PlatformState} {v : Fin 16}

theorem checkedInstallAt {R : Resume.Post} {n : Nat} (handler : Trap.Handler w e sig)
    (h : Ready w e b) (back : UserRun.TrapBacked b.cpu.external) (seg : Trap.Segments b)
    (text : inText b.cpu.RIP) (no : Registry.PC.skip b)
    (away : NoEntry b.cpu.RIP)
    (step : ∀ {k a}, n ≤ k → Span e sig (Trap.Interruption w e sig) n b k a →
      Ready w e a → UserRun.TrapBacked a.cpu.external → Trap.Segments a → SlotModel.Kept b a →
      DataKept b a → Trap.Caches b a → Trap.Matches (view b) (view a) →
      Frame (Resume.StableByte w) b.cpu.external a.cpu.external →
      ¬ Resume.Pending (raiseSignal (sig k) a) →
      ∃ c o, Edge e sig k a c o ∧ InstallInner w e sig k a c o ∧
        RunGuardCold.FaultInstallEffect e sig k a c o ∧ R (k+1) c ∧ Resume.Carries sig k a c) :
    Resume.PlanCost e sig (WithNoEntry (RunGuardCold.FaultInstallTick w e sig)) 1 n b R := by
  refine Trap.afterCheckedPauses handler h back seg text no away ?_ ?_
  · intro k a c o _ pause ctrl skip rx
    exact ⟨⟨⟨.inr ⟨.inl pause,ctrl⟩,PrepCleanup.pauseKept pause,pause.beforeStore⟩,skip⟩,
      .pause h.world pause rx⟩
  · intro k a le path ha ba sa kept data cache mt hf clear
    obtain ⟨c,o,edge,hp,eff,post,carry⟩ := step le path ha ba sa kept data cache mt hf clear
    exact ⟨c,o,edge,⟨⟨hp,fun eq => no (mt.pc.symm.trans eq)⟩,eff⟩,post,carry⟩

end Kernel.Proofs.Direct.SlotModel.FaultDispatch

namespace Kernel.Proofs.Direct.CopyGuard
open Kernel.Spec.Platform
set_option autoImplicit false

abbrev OtherStart (b : PlatformState) := NoEntry b.cpu.RIP

open Lean Elab Command Meta

elab "copy_fault_tick " id:ident " using " prf:term : command => liftTermElabM do
  let n := id.getId
  let env ← getEnv
  let some (.thmInfo d) := env.find? n | throwError "Expected a trap theorem at {n}"
  let name := `Kernel.Proofs.CopyFault ++ n
  let (type,value) ← forallTelescope d.type fun xs body => do
    unless body.isAppOfArity ``Resume.PlanCost 7 do throwError "Expected a costed plan at {n}"
    let start := body.getAppArgs[5]!
    let test ← Term.elabTermEnsuringType prf (mkApp (mkConst ``OtherStart) start)
    Term.synthesizeSyntheticMVarsNoPostponing
    let test ← instantiateMVars test
    let proof := (mkAppN d.value xs).headBeta
    let strengthened := proof.replace fun t =>
      let argsFor (dst : Name) (tail : Nat) :=
        let args := t.getAppArgs
        some (mkAppN (mkConst dst) (args.set! (args.size - tail - 1) test))
      if t.isAppOf ``SlotModel.Trap.afterPausesPhys then
        argsFor ``SlotModel.Trap.afterCheckedPauses 2
      else if t.isAppOf ``SlotModel.FaultDispatch.installPausesAt then
        argsFor ``SlotModel.FaultDispatch.checkedInstallAt 1
      else none
    return (← mkForallFVars xs (mkAppN (mkConst ``NoPlan) body.getAppArgs),
            ← mkLambdaFVars xs strengthened)
  if value.hasMVar || value.hasSorry then throwError "Incomplete single-step proof for {n}"
  addDecl (.thmDecl { name, levelParams := d.levelParams, type, value })

end Kernel.Proofs.Direct.CopyGuard
