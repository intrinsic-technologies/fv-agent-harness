import Kernel.Proofs.BootContinuationSlotSite
import Kernel.Proofs.HighCertPresent
import Kernel.Proofs.HighCertSlot

namespace Kernel.Proofs.Direct
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {w : InitialWorld} {e : PlatformEnv} {y : PlatformState}
  {sig : SignalSchedule} {k : Nat} {op : Form} {pc : Addr} {q : BusCpu}
  {D : Addr → Prop} {m n : Ram} {d : Write}

theorem CpuInput.perturbed [inst : Bindings] (h : CpuInput q) (st : UInt8) (older : Events)
    (fr : Frame Support q.external.ram m) : CpuInput (UserInstr.perturb q st m older) := by
  let s := UserInstr.perturb q st m older
  have alt := h.alternate {q.external with ram := m, status := st} fr
  have core : Core inst s := Core.transfer (s := q) h.armed.model rfl
    (fr.mono fun _ hp => .inr (.inl hp))
  have a := h.armed.cpu
  have r := h.armed.ready
  have f := core.machine.env.features s
  exact ⟨⟨⟨a.cs,a.efer,a.cr4,a.debug,a.aet⟩,
    ⟨r.event,r.active,r.sti,r.movss,r.singleStep,r.taskSwitch,r.breakpoint,r.busLock,
      r.tf,r.rf,r.repeatClear,r.msr⟩,⟨f _,f _,f _,f _,f _,f _⟩,core⟩,alt.code,alt.present⟩

namespace BootPair

variable [Kernel.Proofs.NetworkConfig]

omit [Kernel.Proofs.NetworkConfig] in
theorem regularAvailable (hw : valid w) (hm : restricted w m) {p : Addr}
    (h : HighCert.Available m p) : regular w p :=
  ⟨h.declared hm,HighCert.Support.outside hw h.1⟩

omit [Kernel.Proofs.NetworkConfig] in
private theorem highStore {P : Addr → Prop} {a p : Addr} {bits : Nat} (v : BitVec bits)
    (hw : valid w) (hm : restricted w m) (sub : ∀ p, P p → HighCert.Readable p)
    (store : HighCert.Region P m a p (bits/8)) :
    AgreeOutside (regular w) (memStore n p v) n := by
  intro b hb
  apply memStore_getElem?_of_ne
  rintro i hi rfl
  exact hb (regularAvailable hw hm (store.available sub i hi))

omit [Kernel.Proofs.NetworkConfig] in
theorem highKeep (hw : valid w) (hm : restricted w m) (h : HighCert.Allowed m d) :
    AgreeOutside (regular w) (d.ram n) n := by
  cases d with
  | none => exact fun _ _ => rfl
  | store p v =>
    obtain ⟨a,g⟩ := h
    exact highStore v hw hm (fun _ hp => HighCert.Writable.readable hp) g

omit [Kernel.Proofs.NetworkConfig] in
theorem slotHighKeep (hw : valid w) (hm : restricted w m) (h : SlotModel.HighCert.Allowed m d) :
    AgreeOutside (regular w) (d.ram n) n := by
  cases d with
  | none => exact fun _ _ => rfl
  | store p v =>
    obtain ⟨a,g⟩ := h
    exact highStore v hw hm (fun _ hp => SlotModel.HighCert.Writable.readable hp) g

omit [Kernel.Proofs.NetworkConfig] in
theorem highReexec (hw : valid w) (hm : restricted w y.cpu.external)
    (cpu : @HighCert.Input (bindAt e y) (input e y))
    (vmx : y.cpu.VMX_Operation_Mode = .Outside_VMX_Operation)
    (site : HighCert.Site D pc op) (locality : HighCert.LocalPresent op)
    (ip : y.cpu.RIP = pc) (guard : op.guard (view y)) :
    ∃ t, BusStep e y t ∧ Reexec w e y t := by
  letI : Bindings := bindAt e y
  let q := input e y
  have enc : Encoded y.cpu.RIP op.bytes := ip.symm ▸ site.bytes
  obtain ⟨allowed,t,step,bk,h⟩ := site.checked y.tsc rfl q cpu vmx enc guard
  refine ⟨t,step,?_⟩
  intro older m st fr
  let v := UserInstr.perturb q st m older
  have same := regularFrame (y := y) hw fr
  have alt : HighCert.Input v :=
    ⟨cpu.toCpuInput.perturbed st older same,cpu.root,
      cpu.tables.frame (same.mono fun _ hp => .inr (.inl hp))⟩
  obtain ⟨g,eq⟩ := locality.transfer (x := view y) (y := project v) rfl rfl rfl
    (fun p hp => fr p (regularAvailable hw hm hp)) guard
  obtain ⟨_,u,run,book,other⟩ := site.checked y.tsc rfl v alt vmx enc g
  rw [eq] at other
  refine ⟨u,run,Replayed.ofEffect h other ?_ (fun b => (allowed.log b).2)
    (highKeep hw hm allowed) fr⟩
  change residue u = {residue t with traceEventsRev := (residue t).traceEventsRev ++ older}
  rw [book,bk]
  exact site.trace (eraseBus q) older

omit [Kernel.Proofs.NetworkConfig] in
theorem slotHighReexec (hw : valid w) (hm : restricted w y.cpu.external)
    (cpu : @SlotModel.HighCert.Input (bindAt e y) (input e y))
    (vmx : y.cpu.VMX_Operation_Mode = .Outside_VMX_Operation)
    (site : SlotModel.HighCert.Site D pc op) (locality : HighCert.LocalPresent op)
    (ip : y.cpu.RIP = pc) (guard : op.guard (view y)) :
    ∃ t, BusStep e y t ∧ Reexec w e y t := by
  letI : Bindings := bindAt e y
  let q := input e y
  have enc : Encoded y.cpu.RIP op.bytes := ip.symm ▸ site.bytes
  obtain ⟨allowed,t,step,bk,h⟩ := site.checked y.tsc rfl q cpu vmx enc guard
  refine ⟨t,step,?_⟩
  intro older m st fr
  let v := UserInstr.perturb q st m older
  have same := regularFrame (y := y) hw fr
  have pages : Frame BootPT.area y.cpu.external m := same.mono fun _ hp => .inr (.inl hp)
  have alt : SlotModel.HighCert.Input v :=
    ⟨cpu.toCpuInput.perturbed st older same,cpu.root.frame (pages.mono fun _ hp => hp.1),
      cpu.tables.frame pages⟩
  obtain ⟨g,eq⟩ := locality.transfer (x := view y) (y := project v) rfl rfl rfl
    (fun p hp => fr p (regularAvailable hw hm hp)) guard
  obtain ⟨_,u,run,book,other⟩ := site.checked y.tsc rfl v alt vmx enc g
  rw [eq] at other
  refine ⟨u,run,Replayed.ofEffect h other ?_ (fun b => (allowed.log b).2)
    (slotHighKeep hw hm allowed) fr⟩
  change residue u = {residue t with traceEventsRev := (residue t).traceEventsRev ++ older}
  rw [book,bk]
  exact site.trace (eraseBus q) older

theorem ModelReplay.high (ready : CpuBoundary w e y)
    (clear : ¬ Resume.Pending (raiseSignal (sig k) y))
    (hm : restricted w y.cpu.external) (root : y.cpu.CR3 = 0x1a00000)
    (pages : BootPT.Ready y.cpu.external) (site : HighCert.Site D pc op)
    (locality : HighCert.LocalPresent op) (ip : y.cpu.RIP = pc) (guard : op.guard (view y)) :
    ModelReplay w e sig k y := by
  intro s source start model J x ctx
  let a := raiseSignal (sig k) y
  letI : Bindings := bindAt e a
  have pre := ready.raise (sig k)
  obtain ⟨_,_,_,_,mem,rip,_,cr3,_⟩ := raised_fields (sig k) y
  have cpu : @HighCert.Input (bindAt e a) (input e a) :=
    ⟨pre.cpuInput clear,cr3.trans root,show BootPT.Ready a.cpu.external from mem.symm ▸ pages⟩
  obtain ⟨_,_,xs⟩ := highReexec ready.world (mem.symm ▸ hm) cpu pre.vmx site locality
    (rip.trans ip) (by rw [view_raise]; exact guard)
  exact ModelReplay.reexec xs ctx

end BootPair
end Kernel.Proofs.Direct
