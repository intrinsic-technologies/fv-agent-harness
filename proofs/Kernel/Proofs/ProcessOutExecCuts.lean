import Kernel.Proofs.ProcessOutExecFailed

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside.Exec
open Kernel.Spec.Platform Kernel.Proofs.Checked.Execution
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 550000

theorem execCuts (front : Front) (sweep : Release.ExecSweep) (put : InodePut)
    (load : Load) (context : Context) (release : ProcRelease) (cleanup : Cleanup) :
    Row (fun r => r = 23) := by
  intro w e sig b k i n ip last entry call nr cov lt
  rcases front entry call nr cov lt with done |
    ⟨j,kj,jt,pre,cut,other,⟨m,src,ordinary⟩,words⟩
  · exact done
  have dispatch := imageRoute sweep put cut other src ordinary
  rcases toPoint cut.state cut.covered (Nat.le_of_lt jt) dispatch.toPrefix
    (Preserves.of_step fun _ tick => tick.2) with done | ⟨l,jl,lt',keep,visit,_⟩
  · exact .inl (pre.trans done)
  have head := pre.trans keep
  obtain ⟨_,loader⟩ := load visit cut entry.here.boot
  rcases toPoint visit.state visit.covered (Nat.le_of_lt lt') loader.toPrefix
    (Preserves.of_step fun _ tick => inodeUpdate tick.2) with done |
      ⟨t,lt₁,hi,bytes,out,_⟩
  · exact .inl (head.trans done)
  have upToLoad := head.trans bytes
  rcases out with mapped | failed
  · obtain ⟨_,finish⟩ := context mapped cut words
    rcases toPoint mapped.state mapped.covered (Nat.le_of_lt hi) finish.toPrefix
      (Preserves.of_step fun _ tick => inodeUpdate tick.2) with done |
        ⟨r,tr,upper,tail,fresh,_⟩
    · exact .inl (upToLoad.trans done)
    exact .inr ⟨r,_,by omega,(Nat.le_of_lt upper),rfl,upToLoad.trans tail,.fresh fresh.toExecFreshReady⟩
  obtain ⟨_,failure⟩ := failedPlan release cleanup failed cut words
  rcases toPoint failed.state failed.covered (Nat.le_of_lt hi) failure.toPrefix
    (Preserves.of_step fun _ tick => tick.2) with done |
      ⟨r,tr,upper,tail,wait,atSchedule,_⟩
  · exact .inl (upToLoad.trans done)
  exact .inr ⟨r,_,by omega,(Nat.le_of_lt upper),rfl,upToLoad.trans tail,.exit wait atSchedule⟩

theorem rowOf (front : Front) (sweep : Release.ExecSweep) (put : InodePut)
    (load : Load) (context : Context) (release : ProcRelease) (cleanup : Cleanup) :
    ExecRow := by
  intro w e sig b k i n ip last entry call nr cov lt
  rcases nr with exec | exit
  · exact execCuts front sweep put load context release cleanup entry call exec cov lt
  exact exitRow release cleanup entry call exit cov lt

end Kernel.Proofs.Direct.ProcessOutside.Exec
