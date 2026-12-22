import Kernel.Proofs.BootContinuationBar
import Kernel.Proofs.BootContinuationSlot
import Kernel.Proofs.UserStateTree
import Kernel.Proofs.SlotUc

namespace Kernel.Proofs.Direct.BootPair
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.GrubBoot (Suffix)
open scoped X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 950000

variable {w : InitialWorld} {source tail : PlatformEnv} {s : GrubBoot.State}
  {x y : PlatformState} {original m n : Ram} {sig : SignalSchedule} {k len : Nat}
  {off : Nat} {next : Addr} {src : NicBar.Source} {d : Effect}

def SlotMapAt (y : PlatformState) : Prop :=
  ∀ {m : Ram}, Frame BootPT.area y.cpu.external m → ∀ inst, SlotUc.Mapping inst m y.cpu.CR3

def BarStore (e : PlatformEnv) (y : PlatformState) (len : Nat) (d : Effect) : Prop :=
  letI : Bindings := bindAt e y
  ∀ (q : BusCpu), Schedule.Input q → (∀ inst, SlotUc.Mapping inst q.external.ram q.CR3) →
    NicBar.Backed q.external.ram → q.RIP = y.cpu.RIP → q.GPR = y.cpu.GPR → q.RFLAGS = y.cpu.RFLAGS →
    ∃ t, X86.Machine.step q = some (.next t) ∧
      residue t = record len .store (fun _ => false) (eraseBus q) ∧ Realizes q t d

theorem BarStore.perturb (rule : BarStore tail y len d)
    (cpu : @Schedule.Input (bindAt tail y) (input tail y)) (maps : SlotMapAt y)
    (backed : NicBar.Backed m) (fr : Frame Support y.cpu.external m)
    (st : UInt8) (older : Events) :
    letI : Bindings := bindAt tail y
    let q := UserInstr.perturb (input tail y) st m older
    ∃ t, X86.Machine.step q = some (.next t) ∧
      residue t = record len .store (fun _ => false) (eraseBus q) ∧ Realizes q t d := by
  letI : Bindings := bindAt tail y
  exact rule _ (cpu.perturbed st older fr)
    (maps (fr.mono fun _ hp => .inr (.inl hp))) backed rfl rfl rfl

variable [Kernel.Proofs.NetworkConfig]

omit [Kernel.Proofs.NetworkConfig] in
private theorem barPair (rel : Rel w s original x y)
    (agree : AgreeOn (DeclaredMemory Kernel.Spec.PinnedKernel.pinnedKernel w) m n) (orig : AgreeOutside (DeclaredMemory Kernel.Spec.PinnedKernel.pinnedKernel w) m original) :
    Rel w s original (RunSecurity.replaceRam x m) (RunSecurity.replaceRam y n) :=
  ⟨rel.index,rel.tsc,rel.cursor,rel.nic,rel.trace,
    congrArg (fun cpu : X86.State Ram => {cpu with external := m}) rel.cpu,agree,orig⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem Rel.slotBar (rel : Rel w s original x y) (suffix : Suffix source tail s)
    (hw : valid w) (cpu : @Schedule.Input (bindAt tail y) (input tail y))
    (maps : SlotMapAt y) (backed : NicBar.Backed y.cpu.external)
    (allowed : DeclaredWrite w d.write) (rule : BarStore tail y len d) :
    Attempt w s original source tail x y := by
  apply rel.attemptOfVariants suffix
  intro m n st back off same outside
  have rn : Frame Support y.cpu.external n := fun p hp => off p (outside_mmio hw p hp)
  have rm : Frame Support y.cpu.external m := fun p hp =>
    (same p (support_declared hp)).trans (rn p hp)
  have bn : NicBar.Backed n := fun p lo hi => (back p).mpr (backed p lo hi)
  have bm : NicBar.Backed m := by
    intro p lo hi
    rw [show peek m p = peek n p from same p (barDeclared hw lo hi)]
    exact bn p lo hi
  have left := rule.perturb cpu maps bm rm st s.cpu.traceEventsRev
  have right := rule.perturb cpu maps bn rn st []
  dsimp only at left right
  rw [← rel.perturb suffix] at left
  rw [UserInstr.perturb_nil] at right
  obtain ⟨u,lu,bu,ru⟩ := left
  obtain ⟨v,lv,bv,rv⟩ := right
  rw [show bindAt source x = bindAt tail y from rel.bindings suffix]
  let env := {tail with uartStatus := fun _ => st}
  exact ⟨u,v,lu,lv,BusPair.ofRecord (source := env) (tail := env)
    (barPair rel same outside) ru rv allowed bu bv⟩

theorem ModelReplay.slotBar (hw : valid w) (word : NicBar.Word (NicBar.ptr off))
    (ready : let a := raiseSignal (sig k) y
             @Schedule.Input (bindAt tail a) (input tail a) ∧ SlotMapAt a ∧
               NicBar.Backed a.cpu.external)
    (rule : BarStore tail (raiseSignal (sig k) y) len
      (NicBar.effect next off src (view (raiseSignal (sig k) y)))) :
    ModelReplay w tail sig k y := by
  intro s source start model J b h
  exact (h.rel.raise _).slotBar h.suffix hw ready.1 ready.2.1 ready.2.2
    (DeclaredWrite.bar hw word _) rule

end Kernel.Proofs.Direct.BootPair
