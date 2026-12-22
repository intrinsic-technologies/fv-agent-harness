import Kernel.Proofs.FlowCertTransportEarlyReport

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun.Early
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Registry NicExec
open EntryRestore.Handoff (StringStep)
open scoped Kernel.Proofs.Direct.Service
openEnaInternals
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 500000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b₀ a b c : PlatformState} {i j k n : Nat} {r s : Regs} {on : Bool} {v : BitVec 32}

theorem finishShutdownBootKept (start : AtWait w e b a)
    (out : NicAdmin.StopReturn w e sig j a k c)
    (he : EnvValid c6iMetalLayout e) (hb : Booted pin w e b₀)
    (pre : EgressRun.BeforeTx e sig b₀ i b) (saved : Saved r b.cpu.external)
    (bound : (memLoad b.cpu.external 0x62a9e0 16).toNat ≤ 11)
    (path : BootThroughReset w e sig i b j a) (fields : StringStep b c) :
    Resume.Plan e sig (Kept (ShutdownStep w e sig)) k c (fun l d =>
      StringStep b d ∧ AtReport w e sig b₀ b r false (failureCode (view b)) l d ∧
      d.nic.dev = NicAdmin.ResetPhase.resetting.device ∧ BootThroughReset w e sig i b l d) := by
  have tail := resumeReportBootKept start out he hb (pre.span hb path.noTx) saved bound
  apply (tail.map (Q := Kept (ShutdownStep w e sig))
    (fun _ _ _ _ _ q => q.relabel (.inl q.logged.1))).weaken
  rintro l d ⟨suffix,report,reset,t,x,log,rest,boot⟩
  obtain ⟨q,_,active⟩ := out.active
  have retry := log.silent ⟨q,active⟩
  exact ⟨fields.trans suffix,report,reset,
    path.extend (out.silent.trans (retry.trans rest))
      (out.boot.trans ((log.bootSpan ⟨q,active⟩).trans boot))⟩

theorem offlineBootTraceKept (he : EnvValid c6iMetalLayout e) (hb : Booted pin w e b₀)
    (pre : EgressRun.BeforeTx e sig b₀ i b) (h : NicBar.Ready w e b)
    (pc : b.cpu.RIP = 0x208ed0) (sp : b.cpu.GPR[4] = 0x123fe90)
    (down : memLoad b.cpu.external 0x62a9d8 32 = 0)
    (nz : NanoTime.mhz b.cpu.external ≠ 0) (saved : Saved r b.cpu.external)
    (bound : (memLoad b.cpu.external 0x62a9e0 16).toNat ≤ 11) :
    Resume.Plan e sig (Kept (ShutdownStep w e sig)) i b
      (fun l d => StringStep b d ∧ AtReport w e sig b₀ b r false (failureCode (view b)) l d ∧
        d.nic.dev = NicAdmin.ResetPhase.resetting.device ∧
        BootThroughReset w e sig i b l d) := by
  have stop := (toWaitBootKept (sig := sig) (i := i) he h pre.idle pc sp down).plan
  refine (stop.map (Q := Kept (ShutdownStep w e sig))
    (fun _ _ _ _ _ q => q.relabel (.inl q.logged.1))).bind ?_
  rintro j a ⟨enterDF,start,path⟩
  have args : NicAdmin.Expected .resetting a.cpu.GPR := by
    unfold NicAdmin.Expected
    rw [start.di,start.si]
    decide
  have wait : Resume.Plan e sig (Kept (NicAdmin.ReadCheck w e sig)) j a
      (fun k c => StringStep a c ∧ NicAdmin.StopReturn w e sig j a k c) :=
    wait_statusKept (i := j) (sig := sig) he (.inl rfl) start.ready start.pc start.sp
      start.ret (by decide) args start.reset start.response (start.frequency nz)
  refine (wait.map (Q := Kept (ShutdownStep w e sig))
    (fun _ _ _ _ _ q => q.relabel (.inr q.logged.1))).bind ?_
  rintro k c ⟨waitDF,out⟩
  exact finishShutdownBootKept start out he hb pre saved bound path (enterDF.trans waitDF)

theorem offlineTraceKept (he : EnvValid c6iMetalLayout e) (hb : Booted pin w e b₀)
    (pre : EgressRun.BeforeTx e sig b₀ i b) (h : NicBar.Ready w e b)
    (pc : b.cpu.RIP = 0x208ed0) (sp : b.cpu.GPR[4] = 0x123fe90)
    (down : memLoad b.cpu.external 0x62a9d8 32 = 0)
    (nz : NanoTime.mhz b.cpu.external ≠ 0) (saved : Saved r b.cpu.external)
    (bound : (memLoad b.cpu.external 0x62a9e0 16).toNat ≤ 11) :
    Resume.Plan e sig (Kept (ShutdownStep w e sig)) i b
      (fun l d => StringStep b d ∧ AtReport w e sig b₀ b r false (failureCode (view b)) l d ∧
        d.nic.dev = NicAdmin.ResetPhase.resetting.device ∧
        ThroughReset w e sig i b l d) := by
  apply (offlineBootTraceKept he hb pre h pc sp down nz saved bound).weaken
  rintro _ _ ⟨step,out,reset,path⟩
  exact ⟨step,out,reset,path.toThroughReset⟩

end Kernel.Proofs.Direct.NetRun.Early
