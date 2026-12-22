import Kernel.Proofs.ProcessFilePoolCloseSpec
import Kernel.Proofs.ProcessFilesFrame
import Kernel.Proofs.ProcessOutReleaseLive

namespace Kernel.Proofs.Direct.ProcessFilePool
open Kernel.Spec.Guarantees
open Kernel.Proofs.KernelObjects.Ramfs
open ProcessOutside.Release (Along LiveRow)
open ProcessFiles (generation_read)
set_option autoImplicit false
set_option maxRecDepth 8192

theorem generations {s : TraceStates} {i j : Nat} (kept : Along s i j) :
    Generations s i j := by
  intro u active l lo hi
  have every := kept u (active.imp_right Or.inl)
  rw [generation_read,generation_read]
  induction lo with
  | refl => rfl
  | @step k ik ih =>
    have same : inoId (s (k+1)).cpu.external u.val = inoId (s k).cpu.external u.val := by
      have := inodeAddr_bounds u.isLt
      refine (every k ik hi).load (a := inodeAddr u.val) (n := 64)
        ⟨by omega,by omega,?_⟩
      intro p lower upper
      exact .inl (.inl ⟨lower,by omega⟩)
    exact same.trans (ih (by omega))

theorem generationRow [Kernel.Proofs.NetworkConfig] (row : LiveRow) : GenerationRow := by
  unfold GenerationRow
  dsimp only
  intro w e sig b j i n ip t ent call nr lo user
  obtain ⟨m,d,lt,le,actual,stop,kept⟩ := row ent call nr lo user
  exact ⟨m,d,lt,le,actual,stop,generations kept⟩

end Kernel.Proofs.Direct.ProcessFilePool
