import Kernel.Proofs.Direct
import Kernel.Spec.Guarantees.Definitions
import Kernel.Spec.Guarantees.NicStatus

namespace Kernel.Proofs.Direct.Console
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

variable {d : Destination} {w : InitialWorld} {e : PlatformEnv}
  {state : TraceStates} {obs : TraceEvents} {i j k n : Nat}
  {report rest batch : List Uart.Write} {u : Uart.Write}

def Writes (obs : TraceEvents) (n : Nat) : List Uart.Write :=
  prefixEvents (fun k => (obs k).uartWrites) n

theorem Writes.zero : Writes obs 0 = [] := rfl

theorem Writes.succ : Writes obs (n+1) = Writes obs n ++ (obs n).uartWrites := by
  simp [Writes,prefixEvents,List.range_succ]

theorem Writes.silent (quiet : (obs n).uartWrites = []) : Writes obs (n+1) = Writes obs n := by
  rw [succ,quiet,List.append_nil]

def Silent (obs : TraceEvents) (i n : Nat) : Prop :=
  ∀ k, i ≤ k → k < n → (obs k).uartWrites = []

theorem Silent.single (quiet : (obs n).uartWrites = []) : Silent obs n (n+1) := by
  intro k lo hi
  have : k = n := by omega
  exact this.symm ▸ quiet

theorem Silent.trans (h : Silent obs i j) (g : Silent obs j n) : Silent obs i n := by
  intro k lo hi
  rcases Nat.lt_or_ge k j with hk | hk
  · exact h k lo hk
  · exact g k hk hi

theorem Silent.writes (h : Silent obs i n) (lo : i ≤ n) : Writes obs n = Writes obs i := by
  induction n with
  | zero =>
    have eq : i = 0 := by omega
    subst i
    rfl
  | succ k ih =>
    rcases Nat.lt_or_eq_of_le lo with lt | eq
    · have hk := Nat.le_of_lt_succ lt
      rw [Writes.silent (h k hk (Nat.lt_succ_self k))]
      exact ih (fun j hj hjk => h j hj (Nat.lt_succ_of_lt hjk)) hk
    · rw [eq]

def Hypervisor (e : PlatformEnv) (hv : Bool) : Prop :=
  ∀ s : X86.State Ram, ∀ subleaf, ∃ regs,
    (e.staticBindings.processor.cpuidBinding.call 1 subleaf).run s = (.ok regs, s) ∧
    regs.2.2.1.getLsbD 31 = hv

theorem Hypervisor.ofValid {L : LayoutConfig} (env : EnvValid L e) :
    ∃ hv, Hypervisor e hv := by
  obtain ⟨hv,answers⟩ := env.2.1
  refine ⟨hv,fun s subleaf => ?_⟩
  obtain ⟨_,_,_,regs,run,bit,_⟩ := answers s subleaf
  exact ⟨regs,run,bit⟩

def Anchor (d : Destination) (w : InitialWorld) (e : PlatformEnv) (state : TraceStates)
    (obs : TraceEvents) (j : Nat) (report : List Uart.Write) : Prop :=
  let lm := KernelLinkMap.pinned
  ∃ hv online count,
    (state j).cpu.RIP = lm.bootReportEntryPc ∧ (state j).cpu.CPL = 0 ∧
    count = (ramReadU16 (state j).cpu.external lm.adminCountAddr).toNat ∧ count ≤ 11 ∧
    PublishedStatus state obs j online ∧ Hypervisor e hv ∧
    report = bootReport d w.deviceMac hv online count

theorem Anchor.first (h : Anchor d w e state obs j report) :
    ∃ tail, report = (⟨3,3,false⟩ : Uart.Write) :: tail := by
  obtain ⟨_,_,_,_,_,_,_,_,_,rfl⟩ := h
  exact ⟨_,rfl⟩

def Approved (d : Destination) (w : InitialWorld) (e : PlatformEnv) (state : TraceStates)
    (obs : TraceEvents) (n : Nat) : Prop :=
  Writes obs n ≠ [] → ∃ j < n, ∃ report, Anchor d w e state obs j report ∧
    (Writes obs n).IsPrefix report

theorem Approved.zero : Approved d w e state obs 0 :=
  fun ne => (ne Writes.zero).elim

theorem Approved.through (h : Approved d w e state obs i) (lo : i ≤ n)
    (quiet : Silent obs i n) : Approved d w e state obs n := by
  intro ne
  rw [quiet.writes lo] at ne ⊢
  obtain ⟨j,lt,r,anchor,pre⟩ := h ne
  exact ⟨j,Nat.lt_of_lt_of_le lt lo,r,anchor,pre⟩

theorem Approved.silent (h : Approved d w e state obs n) (quiet : (obs n).uartWrites = []) :
    Approved d w e state obs (n+1) :=
  h.through (Nat.le_succ _) (.single quiet)

theorem Approved.emit (anchor : Anchor d w e state obs j report) (lo : j ≤ n)
    (expected : report = Writes obs n ++ (obs n).uartWrites ++ rest) :
    Approved d w e state obs (n+1) := by
  intro _
  refine ⟨j,Nat.lt_succ_of_le lo,report,anchor,rest,?_⟩
  rw [Writes.succ,expected]

structure Cursor (d : Destination) (w : InitialWorld) (e : PlatformEnv)
    (state : TraceStates) (obs : TraceEvents) (j n : Nat)
    (report rest : List Uart.Write) : Prop where
  anchor : Anchor d w e state obs j report
  initial : Writes obs j = []
  past : j ≤ n
  suffix : report = Writes obs n ++ rest

theorem Cursor.start (anchor : Anchor d w e state obs j report) (empty : Writes obs j = []) :
    Cursor d w e state obs j j report report :=
  ⟨anchor,empty,Nat.le_refl _,by rw [empty,List.nil_append]⟩

theorem Cursor.through (h : Cursor d w e state obs j i report rest)
    (lo : i ≤ n) (quiet : Silent obs i n) : Cursor d w e state obs j n report rest := by
  refine ⟨h.anchor,h.initial,Nat.le_trans h.past lo,?_⟩
  rw [quiet.writes lo]
  exact h.suffix

theorem Cursor.silent (h : Cursor d w e state obs j n report rest)
    (quiet : (obs n).uartWrites = []) : Cursor d w e state obs j (n+1) report rest :=
  h.through (Nat.le_succ _) (.single quiet)

theorem Cursor.consume (h : Cursor d w e state obs j n report (batch ++ rest))
    (written : (obs n).uartWrites = batch) : Cursor d w e state obs j (n+1) report rest := by
  refine ⟨h.anchor,h.initial,Nat.le_succ_of_le h.past,?_⟩
  rw [Writes.succ,written,List.append_assoc]
  exact h.suffix

theorem Cursor.emit (h : Cursor d w e state obs j n report (u :: rest))
    (written : (obs n).uartWrites = [u]) : Cursor d w e state obs j (n+1) report rest :=
  Cursor.consume (batch := [u]) h written

end Kernel.Proofs.Direct.Console
