import Kernel.Proofs.ProcessFilesKey
import Kernel.Proofs.ProcessBoundary

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Execution Kernel.Spec.Statement Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.ProcessView Kernel.Spec.Guarantees.ProcessView.Files
open Kernel.Proofs.KernelObjects.Ramfs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {t : Nat}

theorem intact (hb : Booted pin w e b) (cov : CoveredPrefix e sig b t) :
    ∀ p, w.inPayload 3 p →
      peek (traceWith e sig b t).cpu.external p = peek b.cpu.external p := by
  have replay : Refinement.Match e sig b := ProcessBoundary.replay hb
  rw [replay.state cov]
  intro p key
  exact ProcessBoundary.family.targets.memory.protectedFiles w e sig b hb 3 ((protected_iff hb.1).mpr rfl)
    t p (replay.covered.mp cov) key

theorem userStep (hb : Booted pin w e b) (cov : CoveredPrefix e sig b t)
    (user : (traceWith e sig b t).cpu.CPL = 3) :
    let x := traceWith e sig b t
    FsRun.Protected w x.cpu.external ∧ RamfsInv FsRun.poolWords x.cpu.external ∧
    ∀ i, Transport.live link x i → Transport.procField link x i link.procUidOff ≠ 0 := by
  have replay : Refinement.Match e sig b := ProcessBoundary.replay hb
  rw [replay.state cov] at user ⊢
  rcases (ProcessBoundary.family.work.physical.user hb (replay.covered.mp cov) user).hit with
    ⟨_,_,src⟩ | ⟨priv,_,_⟩
  · exact ⟨src.resources.tables.boot.key,src.resources.tables.boot.fs,
      fun _ live => src.user.system.roles.uid live⟩
  · have bad := priv.symm.trans user
    contradiction

theorem keyAtUser (hb : Booted pin w e b) (cov : CoveredPrefix e sig b t)
    (user : (traceWith e sig b t).cpu.CPL = 3) :
    let x := traceWith e sig b t
    let m := x.cpu.external
    AtPath m [[115,101,99,114,101,116],[97,112,105,95,116,111,107,101,110]] 2 ∧
    generation m 2 = 3 ∧ owner m 2 = 0 ∧ mode m 2 = 0o100400 ∧
    contents m 2 = (w.payload 3).data.toList ∧
    (∀ i, Transport.live link x i → ∀ want, want ≠ 0 →
      ¬ Can m 2 (Transport.procField link x i link.procUidOff).toNat want) ∧
    ∀ o : Description, (ramReadU32 m (Transport.openFileAddr link o.val + 4)).toNat = 1 →
      (ramReadU32 m (Transport.openFileAddr link o.val + 8)).toNat ≠ 2 := by
  obtain ⟨key,_,uids⟩ := userStep hb cov user
  obtain ⟨gen,own,perm⟩ := keyAttributes key
  refine ⟨keyPath key,gen,own,perm,keyContents hb key (intact hb cov),?_,noKeyFile key⟩
  intro i live want nz
  exact keyDenied key _ _ (fun h => uids i live (UInt32.toNat_inj.mp h)) nz

end Kernel.Proofs.Direct.ProcessFiles
