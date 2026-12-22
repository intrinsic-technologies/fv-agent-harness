import Kernel.Proofs.ProcessFilesHandlers
import Kernel.Proofs.ProcessFilesReadReady
import Kernel.Proofs.ProcessFilesOpenReady
import Kernel.Proofs.ProcessFilesCloseReady
import Kernel.Proofs.ProcessFilesClosePhysical
import Kernel.Proofs.ProcessFilesSeekReady
import Kernel.Proofs.ProcessFilesMkdirResult
import Kernel.Proofs.ProcessFilesDupReady
import Kernel.Proofs.ProcessFilesDupPhysical
import Kernel.Proofs.ProcessFilesReadPhysical

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open ProcessView.Files (Number File Inode Description)
open Kernel.Proofs.KernelObjects.Ramfs Kernel.Proofs.SymbolRegions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState}

omit [Kernel.Proofs.NetworkConfig] in
theorem requiredFile {i : Fin 16} {x : PlatformState}
    (num : Number x i) (which : x.cpu.GPR[0].toNat ∈ [0,1,5,6,28]) :
    ∃ o u, File x i x.cpu.GPR[7].toNat o u := by
  rcases num with path | ⟨_,held⟩
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at which path
    omega
  exact held

theorem readWords : WordsFor w e sig b 0 := by
  intro i j n ip l ent call nr num lt user
  change (Checked.Execution.traceWith e sig b j).cpu.GPR[0].toNat = 0 at nr
  obtain ⟨_,_,held⟩ := requiredFile num (by rw [nr]; decide)
  exact (readReady ent call held nr lt user).words

theorem openWords : WordsFor w e sig b 4 := by
  intro i j n ip l ent call nr _ lt user
  exact (openReady ent call nr lt user).words

theorem closeWords : WordsFor w e sig b 5 := by
  intro i j n ip l ent call nr _ lt user
  exact (closeReady ent call nr lt user).words

theorem seekWords : WordsFor w e sig b 6 := by
  intro i j n ip l ent call nr _ lt user
  exact (seekReady ent call nr lt user).words

theorem mkdirWords : WordsFor w e sig b 12 := by
  intro i j n ip l ent call nr _ lt user
  exact (mkdirReady ent call nr lt user).words

theorem dupWords : WordsFor w e sig b 28 := by
  intro i j n ip l ent call nr _ lt user
  exact (dupReady ent call nr lt user).words

theorem closeEffect : EffectFor w e sig b 5 := by
  intro i j t hb cov call nr _ app
  exact closeApplied hb cov call nr app

theorem dupEffect : EffectFor w e sig b 28 := by
  intro i j t hb cov call nr num app
  obtain ⟨_,_,held⟩ := requiredFile num (by rw [nr]; decide)
  exact dupApplied hb cov call nr held app

def RegularAtCall (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) : Prop :=
  let s := traceWith e sig b
  ∀ {i j o u}, Booted pin w e b → CoveredPrefix e sig b (j+1) →
    ProcessView.Call pin s i j → File (s j) i (s j).cpu.GPR[7].toNat o u →
    ofKind (s j).cpu.external o.val = 1 →
      ProcessView.Files.mode (s j).cpu.external u &&& 0o170000 = 0o100000

theorem readEffect (typed : RegularAtCall w e sig b) : EffectFor w e sig b 0 := by
  intro i j t hb cov call nr num app
  obtain ⟨_,_,held⟩ := requiredFile num (by rw [nr]; decide)
  exact readApplied hb cov call nr held (typed hb (cov.mono app.order) call held) app

end Kernel.Proofs.Direct.ProcessFiles
