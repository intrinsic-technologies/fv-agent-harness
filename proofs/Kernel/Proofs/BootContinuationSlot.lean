import Kernel.Proofs.BootContinuationPerturb
import Kernel.Proofs.ScheduleRunSwitch
import Kernel.Proofs.SlotModelWrites

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware Schedule.SlotMem

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1100000

variable {w : InitialWorld} {e : PlatformEnv} {y : PlatformState}
  {q t u : BusCpu} {sig : SignalSchedule} {k : Nat} {older : Events} {m : Ram}
  {st : UInt8} {i : Option (Fin 16)} {d : Effect} {ret : Addr}

omit [Kernel.Proofs.NetworkConfig] in
theorem Schedule.Input.perturbed [inst : Bindings] (h : Schedule.Input q)
    (st : UInt8) (older : Events) (fr : Frame Support q.external.ram m) :
    Schedule.Input (UserInstr.perturb q st m older) := by
  let s := UserInstr.perturb q st m older
  have core : Schedule.SlotCore inst s :=
    h.core.transfer rfl (fr.mono fun _ hp => .inr (.inl hp))
  have a := h.armed.cpu
  have r := h.armed.ready
  have f := core.machine.env.features s
  refine ⟨⟨⟨a.cs,a.efer,a.cr4,a.debug,a.aet⟩,
    ⟨r.event,r.active,r.sti,r.movss,r.singleStep,r.taskSwitch,r.breakpoint,r.busLock,
      r.tf,r.rf,r.repeatClear,r.msr⟩,⟨f _,f _,f _,f _,f _,f _⟩,core⟩,
    h.code.frame (fr.mono fun _ hp => .inl hp),?_⟩
  intro p hp
  change (peek m p).isSome
  rw [fr p (.inr (.inr hp))]
  exact h.present p hp

namespace BootPair

omit [Kernel.Proofs.NetworkConfig] in
theorem regularFrame (hw : valid w) (fr : AgreeOn (regular w) m y.cpu.external) :
    Frame Support y.cpu.external m := fun p hp => fr p (regularSupport hw hp)

omit [Kernel.Proofs.NetworkConfig] in
theorem Replayed.ofEffect
    (first : Realizes q t d) (second : Realizes (UserInstr.perturb q st m older) u d)
    (book : residue u = {residue t with traceEventsRev := t.traceEventsRev ++ older})
    (uart : ∀ b, (d.write.bus b).writesRev = b.writesRev)
    (off : AgreeOutside (regular w) (d.write.ram m) m)
    (fr : AgreeOn (regular w) m q.external.ram) :
    Replayed w older m t u := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · let fill := fun (z : X86.State Unit) (ip : Addr) (regs : Runtime.Array 32 Addr) (fl : Addr) =>
      ({z with external := u.external, RIP := ip, GPR := regs, RFLAGS := fl} : BusCpu)
    change fill (residue u) u.RIP u.GPR u.RFLAGS =
      fill {residue t with traceEventsRev := t.traceEventsRev ++ older} t.RIP t.GPR t.RFLAGS
    rw [book,first.pc,first.regs,first.flags,second.pc,second.regs,second.flags]
  · rw [first.bus,second.bus]
    exact storeJournal _ rfl
  · rw [first.bus,second.bus,uart,uart]
    rfl
  · rw [first.bus,second.bus,Write.projection,Write.projection]
    exact Write.pair (P := regular w) (z := d.write) (m := q.external.ram) (n := m) fr
  · rw [second.bus,Write.projection]
    exact off

omit [Kernel.Proofs.NetworkConfig] in
theorem Replayed.ofSlot
    (hw : valid w) (allowed : SlotModel.Allowed d.write)
    (first : Realizes q t d) (second : Realizes (UserInstr.perturb q st m older) u d)
    (book : residue u = {residue t with traceEventsRev := t.traceEventsRev ++ older})
    (fr : AgreeOn (regular w) m q.external.ram) :
    Replayed w older m t u :=
  .ofEffect first second book (fun b => (allowed.log b).2)
    (fun p hp => allowed.keep m p (fun work => hp (regularSupport hw (.inr (.inr work.input))))) fr

omit [Kernel.Proofs.NetworkConfig] in
private theorem switchPerturb (q : BusCpu) (root : Addr)
    (st : UInt8) (older : Events) (m : Ram) :
    Schedule.afterWriteCr3 (UserInstr.perturb q st m older) root =
      UserInstr.perturb (Schedule.afterWriteCr3 q root) st m older := by
  simp only [Schedule.afterWriteCr3,Schedule.transferInput,UserInstr.perturb,UserInstr.swap,
    finishStep,finishDecoded,withNextIP,afterFetches,beforeFetch,resetStepFields,
    Bool.false_eq_true,↓reduceIte]

omit [Kernel.Proofs.NetworkConfig] in
private theorem installedFrame {n : Ram} (pages : Schedule.Installed n i)
    (same : Frame Support n m) : Schedule.Installed m i := by
  cases i with
  | none => trivial
  | some j => exact SlotSupervisor.Branch.frame pages (same.mono fun _ hp => .inr (.inl hp))

omit [Kernel.Proofs.NetworkConfig] in
private theorem switchReplay (q : BusCpu) (root : Addr) (st : UInt8) (older : Events)
    (fr : AgreeOn (regular w) m q.external.ram) :
    Replayed w older m (Schedule.afterWriteCr3 q root)
      (Schedule.afterWriteCr3 (UserInstr.perturb q st m older) root) := by
  rw [switchPerturb]
  exact ⟨rfl,rfl,rfl,fr,fun _ _ => rfl⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem Reexec.switchRoot (hw : valid w) (h : @Schedule.Input (bindAt e y) (input e y))
    (pc : y.cpu.RIP = 0x2074ec) (vmx : y.cpu.VMX_Operation_Mode = .Outside_VMX_Operation)
    (src : y.cpu.GPR[7] = Schedule.root i) (pages : Schedule.Installed y.cpu.external i) :
    Reexec w e y (Schedule.afterWriteCr3 (input e y) (Schedule.root i)) := by
  letI : Bindings := bindAt e y
  intro older m st fr
  have same := regularFrame (y := y) hw fr
  have alt := h.perturbed st older same
  refine ⟨Schedule.afterWriteCr3 (UserInstr.perturb (input e y) st m older) (Schedule.root i),?_,
    switchReplay (input e y) (Schedule.root i) st older fr⟩
  exact (Schedule.switch_step alt pc vmx i src (installedFrame pages same)).1

theorem ModelReplay.switchRoot (hw : valid w)
    (check : let a := raiseSignal (sig k) y
             @Schedule.Input (bindAt e a) (input e a) ∧ a.cpu.RIP = 0x2074ec ∧
             a.cpu.VMX_Operation_Mode = .Outside_VMX_Operation ∧
             a.cpu.GPR[7] = Schedule.root i ∧ Schedule.Installed a.cpu.external i) :
    ModelReplay w e sig k y := by
  obtain ⟨h,pc,vmx,src,pages⟩ := check
  exact ModelReplay.reexec (Reexec.switchRoot hw h pc vmx src pages)

end BootPair
end Kernel.Proofs.Direct
