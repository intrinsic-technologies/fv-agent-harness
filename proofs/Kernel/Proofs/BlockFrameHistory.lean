import Kernel.Proofs.FsRunEdges
import Kernel.Proofs.World
import Kernel.Spec.Guarantees.ProcessView.Calls

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.BlockFrame
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.ProcessView
open FsRun (number fileKind object KeepsPipe SameChannels)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

structure Same (s : TraceStates) (i : Slot) (j k : Nat) : Prop where
  index : ∀ f, number (s k).cpu.external i f = number (s j).cpu.external i f
  fields : ∀ (f : Fin 32) (o : Fin 128), number (s j).cpu.external i f = o.val + 1 →
    fileKind (s k).cpu.external (o.val + 1) = fileKind (s j).cpu.external (o.val + 1) ∧
    object (s k).cpu.external (o.val + 1) = object (s j).cpu.external (o.val + 1)
  boot : ∀ (f : Fin 32) (o : Fin 128), number (s j).cpu.external i f = o.val + 1 →
    (fileKind (s j).cpu.external (o.val + 1) = 3 ∨
     fileKind (s j).cpu.external (o.val + 1) = 4) →
    Transport.bootPipe link s j (object (s j).cpu.external (o.val + 1)) →
    Transport.bootPipe link s k (object (s j).cpu.external (o.val + 1))
  word : ∀ f, ramReadU32 (s k).cpu.external (Transport.fdAddr link i f) =
    ramReadU32 (s j).cpu.external (Transport.fdAddr link i f)

structure Pending (s : TraceStates) (i : Slot) (j k : Nat) : Prop where
  start : User s j i
  number : nr s j < 4
  away : Away s i j k
  alive : ∀ t, j ≤ t → t ≤ k → Transport.live link (s t) i

structure Guard (s : TraceStates) (i : Slot) (j k : Nat) : Prop where
  start : (s j).cpu.CPL = 3
  allowed : Call pin s i j → nr s j ∉ [4,5,23,27,28,29]
  away : Away s i j k
  alive : ∀ t, j ≤ t → t ≤ k → Transport.live link (s t) i

def History (s : TraceStates) (k : Nat) : Prop :=
  ∀ i j, j < k → Guard s i j k → Same s i j k

def AtUser : Prop :=
  ∀ {w e sig b t v}, Booted pin w e b → Execution.CoveredPrefix e sig b t →
    User (Execution.traceWith e sig b) t v → History (Execution.traceWith e sig b) t

def ToolsFrame : Prop :=
  ∀ {w e sig b t j}, Booted pin w e b → Execution.CoveredPrefix e sig b t →
    let s := Execution.traceWith e sig b
    User s t 1 → j < t → (s j).cpu.CPL = 3 → Away s 1 j t →
    (Call pin s 1 j → nr s j ∉ [4,5,23,27,28,29]) → Same s 1 j t

def Interior (s : TraceStates) (k l : Nat) : Prop :=
  ∀ t, k < t → t < l → (s t).cpu.CPL ≠ 3

variable {s : TraceStates} {j k l : Nat} {i : Slot}

omit [Kernel.Proofs.NetworkConfig] in
theorem Same.refl (s : TraceStates) (i : Slot) (k : Nat) : Same s i k k :=
  ⟨fun _ => rfl,fun _ _ _ => ⟨rfl,rfl⟩,fun _ _ _ _ h => h,fun _ => rfl⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem Same.trans (h : Same s i j k) (g : Same s i k l) : Same s i j l := by
  refine ⟨fun f => (g.index f).trans (h.index f),?_,?_,
    fun f => (g.word f).trans (h.word f)⟩
  · intro f o num
    obtain ⟨tag,obj⟩ := h.fields f o num
    obtain ⟨tag',obj'⟩ := g.fields f o ((h.index f).trans num)
    exact ⟨tag'.trans tag,obj'.trans obj⟩
  intro f o num tag boot
  obtain ⟨kind,obj⟩ := h.fields f o num
  have mid := h.boot f o num tag boot
  rw [← obj] at mid ⊢
  exact g.boot f o ((h.index f).trans num) (by rw [kind]; exact tag) mid

omit [Kernel.Proofs.NetworkConfig] in
theorem Same.of_keep (le : k ≤ l)
    (word : ∀ f, ramReadU32 (s l).cpu.external (Transport.fdAddr link i f) =
      ramReadU32 (s k).cpu.external (Transport.fdAddr link i f))
    (fields : ∀ (f : Fin 32) (o : Fin 128), number (s k).cpu.external i f = o.val + 1 →
      fileKind (s l).cpu.external (o.val + 1) = fileKind (s k).cpu.external (o.val + 1) ∧
      object (s l).cpu.external (o.val + 1) = object (s k).cpu.external (o.val + 1))
    (keep : ∀ p, Transport.bootPipe link s k p → KeepsPipe s k l p) : Same s i k l :=
  ⟨fun f => by
    unfold number
    rw [FsRun.fd_low,FsRun.fd_low,word f],
    fields,fun _ _ _ _ boot => FsRun.boot_after boot le (keep _ boot),word⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem Same.of_channels (le : k ≤ l)
    (keep : ∀ p, Transport.bootPipe link s k p → KeepsPipe s k l p)
    (same : SameChannels (s k).cpu.external (s l).cpu.external) : Same s i k l := by
  refine of_keep le (fun f => (same.fd i f).symm) ?_ keep
  intro f o _
  unfold fileKind object
  rw [Nat.add_sub_cancel,← same.kind o,← same.obj o]
  exact ⟨rfl,rfl⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem Pending.prior (h : Pending s i j l) (le : k ≤ l) : Pending s i j k :=
  ⟨h.start,h.number,fun t lo hi => h.away t lo (by omega),
    fun t lo hi => h.alive t lo (by omega)⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem Pending.other {v : Slot} {u : Nat} (h : Pending s i j l)
    (start : User s u v) (high : 4 ≤ nr s u) (lo : j ≤ u) (hi : u < l) : i ≠ v := by
  rintro rfl
  rcases Nat.eq_or_lt_of_le lo with eq | lt
  · subst u
    exact (Nat.not_le_of_lt h.number) high
  exact h.away u lt hi start

theorem Pending.guard (h : Pending s i j k) : Guard s i j k := by
  refine ⟨h.start.1,?_,h.away,h.alive⟩
  intro _ bad
  have := h.number
  simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
  rcases bad with e | e | e | e | e | e <;> omega

theorem Guard.prior (h : Guard s i j l) (le : k ≤ l) : Guard s i j k :=
  ⟨h.start,h.allowed,fun t lo hi => h.away t lo (by omega),
    fun t lo hi => h.alive t lo (by omega)⟩

theorem History.pending (hist : History s k) (lt : j < k) (h : Pending s i j k) :
    Same s i j k := hist i j lt h.guard

theorem History.start (first : FirstUser s k) : History s k :=
  fun _ j lt h => (first.2 j lt h.start).elim

theorem History.step (old : History s k) (le : k ≤ l) (inside : Interior s k l)
    (frame : ∀ i j, j ≤ k → j < l → Guard s i j l → Same s i k l) : History s l := by
  intro i j lt h
  have pre : j ≤ k := Nat.le_of_not_lt fun hi => inside j hi lt h.start
  have cur := frame i j pre lt h
  rcases Nat.eq_or_lt_of_le pre with eq | prior
  · subst j
    exact cur
  exact (old i j prior (h.prior le)).trans cur

theorem History.channels (old : History s k) (le : k ≤ l) (inside : Interior s k l)
    (keep : ∀ p, Transport.bootPipe link s k p → KeepsPipe s k l p)
    (same : SameChannels (s k).cpu.external (s l).cpu.external) : History s l :=
  old.step le inside fun _ _ _ _ _ => Same.of_channels le keep same

end Kernel.Proofs.Direct.BlockFrame
