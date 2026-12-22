import Kernel.Proofs.ProcessFilesSeekEffectSpec
import Kernel.Proofs.ProcessFilesSeekPhysical
import Kernel.Proofs.ProcessFileRegular

namespace Kernel.Proofs.Direct.ProcessFiles
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Execution Kernel.Spec.Statement Kernel.Spec.Guarantees
open Kernel.Proofs.KernelObjects.Ramfs
open SlotModel.SysSeek (ReadByte Decision classify)
open ProcessView.Files (File Inode Description mode Seek)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

private theorem seekRewind {x y : PlatformState} {i : Fin 16} {fd : Nat}
    {o : Description} {u : Inode} (held : File x i fd o u)
    (kind : ofKind x.cpu.external o.val = 2)
    (dir : mode x.cpu.external u &&& 0o170000 = 0o40000)
    (ans : y.cpu.GPR[0] =
      (classify x.cpu.external o x.cpu.GPR[6] x.cpu.GPR[2]).result)
    (fr : Frame ReadByte
      ((classify x.cpu.external o x.cpu.GPR[6] x.cpu.GPR[2]).update x.cpu.external)
        y.cpu.external)
    (ok : y.cpu.GPR[0].toInt ≥ 0) :
    Seek x y i fd x.cpu.GPR[2].toNat y.cpu.GPR[0].toNat := by
  have tables : Frame FsRun.TableBytes x.cpu.external y.cpu.external :=
    (Decision.fields _ _).trans (fr.mono fun _ hp => .inl hp)
  refine ⟨o,u,held,file_frame tables held,?_⟩
  have ne : ofKind x.cpu.external o.val ≠ 1 := by rw [kind]; decide
  rw [ans] at ok ⊢
  rw [classify,ite_eq_right ne,ite_eq_left kind] at fr ok ⊢
  by_cases both : x.cpu.GPR[2] ||| x.cpu.GPR[6] = 0
  · rw [ite_eq_left both] at fr ⊢
    have zero (a b : Addr) (h : a ||| b = 0) : a = 0 ∧ b = 0 := by bv_kernel
    obtain ⟨a,b⟩ := zero _ _ both
    refine ⟨seekPosition fr rfl,?_⟩
    simp only [ite_eq_left dir,a,b]
    exact ⟨rfl,rfl,rfl⟩
  rw [ite_eq_right both] at ok
  exact absurd ok (by decide)

theorem seekEffect [Kernel.Proofs.NetworkConfig] {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b : PlatformState} (typed : FileAtCall w e sig b) : SeekEffect w e sig b := by
  intro i j t hb cov call nr num app
  rcases num with path | ⟨_,o,u,held⟩
  · rw [nr] at path
    exact absurd path (by decide)
  have kinds := typed hb (cov.mono app.order) call held
  obtain ⟨delta,applySeek⟩ := seekApplied hb cov call nr held app
  rcases kind_at held with regular | directory
  · obtain ⟨reg,low⟩ := kinds.1 regular
    refine applySeek ?_ low
    rw [regular,reg]
    decide
  refine ⟨delta,?_,fun mkdir => absurd (nr.symm.trans mkdir) (by decide)⟩
  by_cases bad : (traceWith e sig b t).cpu.GPR[0].toInt < 0
  · exact .inl bad
  right
  simp only [ProcessView.Files.Success,nr]
  have sim : Refinement.Match e sig b := ProcessBoundary.replay hb
  obtain ⟨ent,_,_,issued⟩ := ProcessBoundary.issued hb (cov.mono app.order) call
  have pre := sim.state (cov.mono (Nat.le_of_lt app.order))
  have seen := app.pc
  rw [sim.state cov] at seen
  obtain ⟨m,le,applied,ans⟩ := seekResult ent issued (by rw [← pre]; exact nr)
    app.order (.inr seen)
  have same := unique (physicalApplied sim (cov.mono le) applied) app
  subst m
  obtain ⟨result,fr⟩ := ans.decision ent.src.resources.tables (o := o) (u := u)
    (by rw [← pre]; exact held)
  rw [← pre,← sim.state cov] at result fr
  exact seekRewind held directory (kinds.2 directory) result fr (by omega)

end Kernel.Proofs.Direct.ProcessFiles
