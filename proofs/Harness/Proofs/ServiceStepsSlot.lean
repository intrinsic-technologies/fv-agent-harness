import Harness.Proofs.ServiceMainClock
import Harness.Proofs.ServiceMainMove
import Harness.Proofs.PipeCallEvents

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Slot
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Harness.Spec.Runtime
open Pipes (Tape)
open Secure
open Launch.Machine (Inputs srcEnd)
open Http.Cpu (At)

open Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World Kernel.Spec.Layout
  Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution Kernel.Spec.PageTable in
def pageOf (r : KernelRun) (k : Nat) :=
  ramReadBytes (r.state k).cpu.external privatePage.base 4096

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
    {s t u a b : X86.State σ} {env : Environment σ} {log : Tape}
    {r : KernelRun} {k i j m n : Nat} {p : Code.Port} {f : Foreign}
    {e : Secure.Event σ} {xs ys es : List (Secure.Event σ)}

structure Entry (r : KernelRun) (k : Nat) (s : X86.State σ) : Prop where
  image : r.world.elfService = ServiceElf.image
  atStart : At s 0
  stackRead : DataReadable s (stackPtr s) 8
  stackRoom : Lower s (Code.aligned s) 18
  high : srcEnd+144 ≤ (Code.aligned s).toNat
  input : Inputs s (pageOf r k)

def Quiet (log : Tape) (i j : Nat) :=
  ∀ l, i ≤ l → l < j → (log l).event.incoming .request = [] ∧ (log l).event.out .reply = []

structure Resume (env : Environment σ) (a b : X86.State σ) (bs : Bytes) : Prop where
  syscall : env.syscall a b
  ready : ReadyToStep b
  ip : b.RIP = a.RIP + 2
  saved : Keep a b [0,1,11]
  image : Mapped ServiceElf.image b
  length : bs.length = copied a (gpr b 0)
  memory : Binary.Change a b (gpr a 6).toNat
    ((gpr a 6).toNat + if gpr a 0 = 0 then bs.length else 0)
  read : gpr a 0 = 0 → Resident b.external (gpr a 6) bs
  write : gpr a 0 = 1 → Resident a.external (gpr a 6) bs

def Binding (env : Environment σ) (log : Tape) (l : Nat) : Secure.Event σ → Prop
  | .external f a b =>
    env.external f a b ∧ (log l).event.incoming .request = [] ∧ (log l).event.out .reply = []
  | .syscall a b =>
    ((∀ p : Code.Port, a.RIP ≠ pcAt p.site) ∧ env.syscall a b ∧
      (log l).event.incoming .request = [] ∧ (log l).event.out .reply = []) ∨
    (∃ p : Code.Port, a.RIP = pcAt p.site ∧ ∃ bs, Resume env a b bs ∧
      (log l).event.incoming .request = (if gpr a 0 = 0 then bs else []) ∧
      (log l).event.out .reply = (if gpr a 0 = 1 then bs else []))

inductive Timeline (env : Environment σ) (log : Tape) :
    Nat → Nat → List (Secure.Event σ) → Prop
  | nil {i j : Nat} (le : i ≤ j) (empty : Quiet log i j) : Timeline env log i j []
  | cons {i l j : Nat} {e : Secure.Event σ} {es : List (Secure.Event σ)} (le : i ≤ l) (gap : Quiet log i l) (step : Binding env log l e)
      (tail : Timeline env log (l+1) j es) : Timeline env log i j (e :: es)

theorem Timeline.length (h : Timeline env log i j es) : i + es.length ≤ j := by
  induction h with
  | nil le _ => exact le
  | cons le _ _ _ ih => rw [List.length_cons]; omega

theorem Timeline.order (h : Timeline env log i j es) : i ≤ j := Nat.le_trans
  (Nat.le_add_right i _) h.length

theorem Timeline.empty (h : Timeline env log i j []) : Quiet log i j := by
  cases h with
  | nil _ q => exact q

theorem Timeline.one (h : Timeline env log i j [e]) :
    ∃ l, i ≤ l ∧ l < j ∧ Binding env log l e ∧ Quiet log i l ∧ Quiet log (l+1) j := by
  cases h with
  | cons le gap step tail => exact ⟨_,le,tail.order,step,gap,tail.empty⟩

omit [Bindings] in
private theorem quietMiddle {l : Nat} (before : Quiet log i l) (after : Quiet log (l+1) j)
    (atTick : (log l).event.incoming .request = [] ∧ (log l).event.out .reply = []) :
    Quiet log i j := by
  intro x lo hi
  by_cases lt : x < l
  · exact before x lo lt
  by_cases eq : x = l
  · subst x; exact atTick
  exact after x (by omega) hi

theorem Timeline.external (h : Timeline env log i j [.external f a b]) :
    i < j ∧ Quiet log i j := by
  obtain ⟨l,lo,hi,row,first,last⟩ := h.one
  exact ⟨by omega,quietMiddle first last row.2⟩

end JobChannel.HTTPS.Agent.ServiceElf.Slot
