import Kernel.Proofs.Certificate
import Kernel.Proofs.RunSecurityBus

namespace Kernel.Proofs.Direct
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def Support (p : Addr) : Prop := imm p ∨ BootPT.area p ∨ Inputs p

theorem Support.low {p : Addr} (hp : Support p) : p.toNat < 2^30 := by
  unfold Support imm inText inRO Inputs InitialArg Workspace inData BootPT.area inBSS ModuleInput at hp
  omega

theorem Support.workspace {p} (h : Workspace p) : Support p := .inr (.inr (.inl h))

variable {w : InitialWorld} {e : PlatformEnv} {b c : PlatformState}
variable {P : Addr → Prop} {s t u : BusCpu} {d : Effect}

theorem outside_mmio (hw : valid w) (p : Addr) (h : Support p) : ¬ MmioMemory w p := by
  have low := h.low
  unfold MmioMemory
  rw [nic_addr hw]
  change ¬ ((0xa8000000 ≤ p.toNat ∧ p.toNat < 0xa8002000) ∨
    (0xea600000 ≤ p.toNat ∧ p.toNat < 0xea601000))
  omega

theorem outside_payload (hw : valid w) (id : InodeId) (p : Addr) (h : Support p) :
    ¬ w.inPayload id p := by
  rw [payload_iff hw]
  have := h.low
  omega

theorem CpuInput.alternate [inst : Bindings] (h : CpuInput s) (other : Uart.Bus)
    (r : Frame Support s.external.ram other.ram) : CpuInput {s with external := other} := by
  let t := {s with external := other}
  have map : Core inst t := Core.transfer (s := s) h.armed.model rfl
    (r.mono fun _ hp => Or.inr (.inl hp))
  have q := h.armed.ready
  have cpu := h.armed.cpu
  have f := map.machine.env.features t
  refine ⟨⟨⟨cpu.cs,cpu.efer,cpu.cr4,cpu.debug,cpu.aet⟩,
    ⟨q.event,q.active,q.sti,q.movss,q.singleStep,q.taskSwitch,q.breakpoint,q.busLock,
     q.tf,q.rf,q.repeatClear,q.msr⟩,
    ⟨f _,f _,f _,f _,f _,f _⟩,map⟩,
    h.code.frame (r.mono fun _ hp => Or.inl hp),?_⟩
  intro p hp
  change (peek other.ram p).isSome
  rw [r p (.inr (.inr hp))]
  exact h.present p hp

theorem Realizes.full {s' : BusCpu} (h : Realizes s t d) (j : Realizes s' u d)
    (r : residue t = residue u) : {t with external := u.external} = u := by
  let fill := fun (x : X86.State Unit) (ip : Addr) (regs : Runtime.Array 32 Addr)
      (fl : Addr) => {x with external := u.external, RIP := ip, GPR := regs, RFLAGS := fl}
  change fill (residue t) t.RIP t.GPR t.RFLAGS = fill (residue u) u.RIP u.GPR u.RFLAGS
  rw [r,h.pc,h.regs,h.flags,j.pc,j.regs,j.flags]

theorem Write.pair {z : Write} {m n : Ram} (h : Frame P m n) :
    Frame P (z.ram m) (z.ram n) := by
  cases z with
  | none => exact h
  | store => exact h.storeBoth _ _

structure Replay (P : Addr → Prop) (t u : BusCpu) (other : Uart.Bus) : Prop where
  agree : RunSecurity.BusAgree P t u
  untouched : AgreeOn P u.external.ram other.ram
  journal : t.external.storesRev = u.external.storesRev

theorem Realizes.replay {other : Uart.Bus} (h : Realizes s t d)
    (j : Realizes {s with external := other} u d) (r : residue t = residue u)
    (hw : d.write.allowed) (sep : ∀ p, Support p → ¬ P p)
    (same : AgreeOutside P other.ram s.external.ram)
    (log : s.external.storesRev = other.storesRev)
    (out : s.external.writesRev = other.writesRev) : Replay P t u other := by
  have wr := Write.log hw s.external
  have wr' := Write.log hw other
  have ht : t.external = d.write.bus s.external := h.bus
  have hu : u.external = d.write.bus other := j.bus
  have mem : Frame (fun p => ¬ P p) s.external.ram other.ram := same
  refine ⟨⟨h.full j r,?_,?_⟩,?_,?_⟩
  · rw [ht,hu,wr.2,wr'.2,out]
  · rw [ht,hu,Write.projection,Write.projection]
    exact fun p hp => (Write.pair (z := d.write) mem p hp).symm
  · rw [hu,Write.projection]
    exact fun p hp => Write.keep hw _ p fun h => sep p (.workspace h) hp
  · rw [ht,hu,wr.1,wr'.1,log]

theorem Site.replay [inst : Bindings] {op : Form} (site : Site s.RIP op)
    (tick : Addr) (time : ReadsTime inst tick) (vmx : s.VMX_Operation_Mode = .Outside_VMX_Operation)
    (h : CpuInput s) (guard : op.guard (project s)) (other : Uart.Bus)
    (sep : ∀ p, Support p → ¬ P p) (same : AgreeOutside P other.ram s.external.ram)
    (log : s.external.storesRev = other.storesRev)
    (out : s.external.writesRev = other.writesRev) :
    ∃ t u, X86.Machine.step s = some (.next t) ∧
      X86.Machine.step {s with external := other} = some (.next u) ∧ Replay P t u other := by
  let s' := {s with external := other}
  have frame : Frame Support s.external.ram other.ram := fun p h => same p (sep p h)
  have alt := h.alternate other frame
  have related : Matches (project s) (project s') := ⟨rfl,rfl,rfl,
    frame.mono fun _ hp => .inr (.inr hp)⟩
  obtain ⟨g,eq⟩ := site.stable related guard
  obtain ⟨allowed,t,st,book,first⟩ := site.checked tick time s h vmx site.bytes guard
  obtain ⟨_,u,su,book',second⟩ := site.checked tick time s' alt vmx site.bytes g
  rw [eq] at second
  exact ⟨_,_,st,su,first.replay second (book.trans book'.symm) allowed sep same log out⟩

end Kernel.Proofs.Direct
