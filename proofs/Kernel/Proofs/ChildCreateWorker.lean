import Kernel.Proofs.ChildCreateWorkerSpec
import Kernel.Proofs.BlockFrameHistory

variable [Kernel.Proofs.NetworkConfig]

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
namespace Kernel.Proofs.Direct.ChildCreate
open Kernel.Spec Kernel.Spec.World Kernel.Spec.Platform Kernel.Spec.Statement
open Kernel.Spec.Guarantees Kernel.Spec.Execution
open ProcessView (User Call Away nr link)
open BlockFrame (Same)
open FsRun (number Balanced)

def WorkerHistory : Prop :=
  ∀ {w e sig b t j}, Booted pin w e b → CoveredPrefix e sig b t →
    let s := traceWith e sig b
    User s t 1 → j < t → (s j).cpu.CPL = 3 → Away s 1 j t →
    (Call pin s 1 j → nr s j ∉ [4,5,23,27,28,29]) → Same s 1 j t

variable {x y z : PlatformState} {w : InitialWorld} {e : PlatformEnv}
  {sig : SignalSchedule} {b : PlatformState} {u j l : Nat}

omit [Kernel.Proofs.NetworkConfig] in
theorem WorkerFields.trans (a : WorkerFields x y) (b : WorkerFields y z) :
    WorkerFields x z := by
  refine ⟨fun f => (b.index f).trans (a.index f),?_⟩
  intro f o slot
  obtain ⟨tag,obj⟩ := a.fields f o slot
  obtain ⟨tag',obj'⟩ := b.fields f o ((a.index f).trans slot)
  exact ⟨tag'.trans tag,obj'.trans obj⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem WorkerFields.available (h : WorkerFields x y) (free : Available x.cpu.external) :
    Available y.cpu.external := by
  have low (f : Fin 32) : ramReadU16 y.cpu.external (Transport.fdAddr link 1 f) =
      ramReadU16 x.cpu.external (Transport.fdAddr link 1 f) :=
    UInt16.toNat_inj.mp (h.index f)
  dsimp only [Available]
  rw [low 0,low 1,low 2,low 3]
  exact free

omit [Kernel.Proofs.NetworkConfig] in
theorem WorkerFields.binding (h : WorkerFields x y) (bal : Balanced y.cpu.external)
    {fd : Nat} {row : Fin 16} {write : Bool} (before : Binding x 1 fd row write) :
    Binding y 1 fd row write := by
  obtain ⟨f,rfl,o,num,kind,obj⟩ := before.cell
  obtain ⟨tag,line⟩ := h.fields f o num
  exact Cell.binding (f := f) bal ⟨o,(h.index f).trans num,tag.trans kind,line.trans obj⟩

theorem userBalanced (hb : Booted pin w e b) (cov : CoveredPrefix e sig b l)
    (stop : User (traceWith e sig b) l 1) : Balanced (traceWith e sig b l).cpu.external := by
  rw [(ProcessBoundary.replay (sig := sig) hb).state cov]
  exact (ProcessBoundary.visit hb cov stop).2.resources.tables.balanced

private theorem later (frame : WorkerHistory) (hb : Booted pin w e b)
    (cov : CoveredPrefix e sig b l) (stop : User (traceWith e sig b) l 1)
    (atU : (traceWith e sig b u).cpu.CPL = 3) (le : u ≤ l)
    (away : ∀ h, u ≤ h → h < l → ¬ User (traceWith e sig b) h 1) :
    WorkerFields (traceWith e sig b u) (traceWith e sig b l) := by
  rcases Nat.eq_or_lt_of_le le with rfl | lt
  · exact ⟨fun _ => rfl,fun _ _ _ => ⟨rfl,rfl⟩⟩
  have same := frame hb cov stop lt atU (fun h lo hi => away h (Nat.le_of_lt lo) hi)
    (fun call => (away u (Nat.le_refl _) lt ⟨call.1,call.2.1⟩).elim)
  exact ⟨same.index,same.fields⟩

theorem savedWorker (first : FirstWorker) (frame : WorkerHistory) : SavedWorker := by
  intro w e sig b result m x l ready le cov stop away
  obtain ⟨u,lo,hi,atU,keep,_⟩ := first ready le cov stop
  exact keep.trans (later frame ready.boot cov stop atU hi
    fun h low => away h (Nat.le_trans lo low))

end Kernel.Proofs.Direct.ChildCreate

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
namespace Kernel.Proofs.Direct.ChildCreate
open Kernel.Spec Kernel.Spec.World Kernel.Spec.Platform Kernel.Spec.Statement
open Kernel.Spec.Guarantees Kernel.Spec.Execution
open ProcessView (User Call Away nr)

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState}
  {f : Fin 32} {row : Fin 16} {write : Bool} {j l : Nat}

def Allowed (s : TraceStates) (f : Fin 32) (j : Nat) : Prop :=
  nr s j = 22 ∨ nr s j = 0 ∨ nr s j = 30 ∨ (nr s j = 5 ∧ (s j).cpu.GPR[7].toNat ≠ f.val)

private theorem one (frame : WorkerHistory) (close : CloseOther)
    (hb : Booted pin w e b) (cov : CoveredPrefix e sig b l)
    (start : User (traceWith e sig b) j 1) (lt : j < l)
    (stop : User (traceWith e sig b) l 1) (away : Away (traceWith e sig b) 1 j l)
    (allowed : Call pin (traceWith e sig b) 1 j → Allowed (traceWith e sig b) f j)
    (old : Binding (traceWith e sig b j) 1 f.val row write) :
    Binding (traceWith e sig b l) 1 f.val row write := by
  by_cases hit : Call pin (traceWith e sig b) 1 j ∧ nr (traceWith e sig b) j = 5
  · have miss : (traceWith e sig b j).cpu.GPR[7].toNat ≠ f.val := by
      have h := allowed hit.1
      have h5 := hit.2
      unfold Allowed at h
      omega
    exact close hb cov hit.1 hit.2 lt away stop f row write (Ne.symm miss) old
  have same := frame hb cov stop lt start.1 away (by
    intro call bad
    have h := allowed call
    have no : nr (traceWith e sig b) j ≠ 5 := fun h5 => hit ⟨call,h5⟩
    unfold Allowed at h
    rcases h with eq | eq | eq | ⟨eq,_⟩
    · rw [eq] at bad
      exact absurd bad (by decide)
    · rw [eq] at bad
      exact absurd bad (by decide)
    · rw [eq] at bad
      exact absurd bad (by decide)
    exact no eq)
  have fields : WorkerFields (traceWith e sig b j) (traceWith e sig b l) :=
    ⟨same.index,same.fields⟩
  exact fields.binding (userBalanced hb cov stop) old

theorem keep (frame : WorkerHistory) (close : CloseOther)
    (hb : Booted pin w e b) (cov : CoveredPrefix e sig b l)
    (start : User (traceWith e sig b) j 1) (le : j ≤ l)
    (stop : User (traceWith e sig b) l 1)
    (allowed : ∀ h, j ≤ h → h < l →
      Call pin (traceWith e sig b) 1 h → Allowed (traceWith e sig b) f h)
    (old : Binding (traceWith e sig b j) 1 f.val row write) :
    Binding (traceWith e sig b l) 1 f.val row write := by
  suffices ∀ fuel : Nat, l - j < fuel → Binding (traceWith e sig b l) 1 f.val row write from
    this (l+1) (by omega)
  intro fuel
  induction fuel generalizing j l with
  | zero => omega
  | succ fuel ih =>
    intro bound
    rcases Nat.eq_or_lt_of_le le with rfl | lt
    · exact old
    by_cases middle : ∃ m, j < m ∧ m < l ∧ User (traceWith e sig b) m 1
    · obtain ⟨m,lo,hi,seen⟩ := middle
      have mid := ih (cov.mono (Nat.le_of_lt hi)) start (Nat.le_of_lt lo) seen
        (fun h a b => allowed h a (Nat.lt_trans b hi)) old (by omega)
      exact ih cov seen (Nat.le_of_lt hi) stop
        (fun h a => allowed h (Nat.le_trans (Nat.le_of_lt lo) a)) mid (by omega)
    exact one frame close hb cov start lt stop (fun m lo hi seen => middle ⟨m,lo,hi,seen⟩)
      (allowed j (Nat.le_refl _) lt) old

end Kernel.Proofs.Direct.ChildCreate
