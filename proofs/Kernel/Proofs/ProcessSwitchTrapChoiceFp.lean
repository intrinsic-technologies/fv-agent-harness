import Kernel.Proofs.ProcessSwitchTrapLoadFp
import Kernel.Proofs.ProcessSwitchInstallFp
import Kernel.Proofs.ProcessSwitchTrapInstall

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSwitch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open RunGuardCold
open SlotModel.Schedule (stateWord LoadSite InstallBytes)
open SlotModel.FaultDispatch (Context RestorePoint restoreReachedSimd)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 610000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x z : PlatformState} {ret : Addr} {k l : Nat} {v i : Fin 16}

private theorem trapInstallFp (h : WaitingScan w e sig b k x none ret)
    (ctx : Context w e x) (loc : LoadSite v x) (outer : memLoad x.cpu.external 0x123ff48 64 = ret)
    (active : stateWord x.cpu.external v = 1)
    (le : k ≤ l) (user : (traceWith e sig b l).cpu.CPL = 3) :
    ∃ d c, k + 27 ≤ d ∧ d < l ∧ RestorePoint w e sig b k x v ret d c ∧
      ∀ s, SavedSimd v s x.cpu.external → Simd s c := by
  have hb := h.boot
  have gdt := h.common.tables.gdt (UserInstr.placeholder_boot hb)
  have plan := SlotModel.Schedule.carry_prior
    (restoreReachedSimd (k := k) (sig := sig) hb.2.1 hb.1 ctx loc
      (h.loadTarget active) h.common.memory gdt) h.prior
  obtain ⟨d,c,lo,hi,path,act,⟨r,load⟩,pr⟩ := beforeUser plan (fun tick => installEnd tick)
    h.actual h.covered ctx.ready.core.priv le user
  have word : memLoad c.cpu.external 0x123ff48 64 = ret :=
    (r.loaded.frame.load (n := 64) InstallBytes.outer).trans outer
  have typed := path.map fun _ _ _ _ _ s => FaultInstallStep.restore s
  exact ⟨d,c,lo,hi,⟨typed.map fun _ _ _ _ edge hit => hit.checked edge,typed,lo,r,word,pr,
    (path.traced h.actual h.covered).1,act⟩,load⟩

theorem FpHeld.trapInstall (held : FpHeld i z x) (p : ParkFacts w e sig b none ret false k x)
    (allowed : ret = 0x20749b ∨ ret = 0x2071d0) (ctx : Context w e x)
    (pick : ParkChoice v ret (view x)) (run : stateWord x.cpu.external v = 1)
    (le : k ≤ l) (user : (traceWith e sig b l).cpu.CPL = 3) :
    ∃ q y d c, k < q ∧ q + 27 ≤ d ∧ d < l ∧ WaitingScan w e sig b q y none ret ∧
      stateWord y.cpu.external v = 1 ∧ RestorePoint w e sig b q y v ret d c ∧
      FpSelected i v z c := by
  obtain ⟨n,cost,plan⟩ := (p.scan p.clearOwner).loadTrace allowed ctx pick run
  have log := plan.map (Q := ParkScanTick w e sig (some 0)) fun _ _ _ _ _ s => .inl s
  obtain ⟨q,y,lo,hi,_,_,pre,ctx',loc,word,active,_⟩ :=
    byUser log (fun tick => tick.root.1.1.1.priv.1) p.actual p.covered le user
  obtain ⟨d,c,bound,lt,point,load⟩ := trapInstallFp pre.state ctx' loc word active hi user
  have fr := pre.frame.mono (Q := ParkOutside) fun _ hp => ParkOutside.idle hp
  have kept := (ParkOutside.peer fr i).image
  have saved := (held.saved (fpEmptyOwner p.clearOwner)).frame kept
  refine ⟨q,y,d,c,by omega,bound,lt,pre.state,active,point,?_,
    fun _ => saved.frame ((trapPreserved p.boot.1 point).peer i).image⟩
  intro same
  subst i
  exact load z saved

end Kernel.Proofs.Direct.ProcessSwitch
