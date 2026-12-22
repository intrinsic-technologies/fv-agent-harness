import Kernel.Proofs.UserAccessRead
import Kernel.Proofs.UserAccessWrite
import Kernel.Proofs.UserAccessWritable

namespace Kernel.Proofs.Direct.UserAccess
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

structure AccessState (inst : Bindings) (i : Fin 16) (s : BusCpu) : Prop where
  hardware : UserState.Hardware inst i s
  holes : Holes s.external.ram
  backed : UserRun.SlotBacked s.external.ram i

variable {i : Fin 16} {s z t u : BusCpu} {ops : Stores} {m n : Ram}
variable {es : List (String × String)}

theorem variantAfter (v : UserInstr.Prefix.Variant i s z) (k : Nat) :
    UserInstr.Prefix.Variant i (afterFetches s k) (afterFetches z k) := by
  obtain ⟨st,m,ev,ha,rfl⟩ := v
  exact ⟨st,m,ev,ha,rfl⟩

theorem variantLoad (v : UserInstr.Prefix.Variant i s z) :
    UserInstr.Prefix.Variant i (dataAccess s "load") (dataAccess z "load") := by
  obtain ⟨st,m,ev,ha,rfl⟩ := v
  exact ⟨st,m,ev,ha,rfl⟩

theorem variantNext (v : UserInstr.Prefix.Variant i s z) (ip : Addr) :
    UserInstr.Prefix.Variant i {s with Next_IP := ip} {z with Next_IP := ip} := by
  obtain ⟨st,m,ev,ha,rfl⟩ := v
  exact ⟨st,m,ev,ha,rfl⟩

theorem variantMap (v : UserInstr.Prefix.Variant i s z) (f : BusCpu → BusCpu)
    (ram : (f s).external.ram = s.external.ram)
    (commutes : ∀ st m ev, f (UserInstr.perturb s st m ev) = UserInstr.perturb (f s) st m ev) :
    UserInstr.Prefix.Variant i (f s) (f z) := by
  obtain ⟨st,m,ev,ha,rfl⟩ := v
  exact ⟨st,m,ev,by rw [ram]; exact ha,commutes st m ev⟩

theorem variantReplay (rep : UserInstr.ReplayWith es t u m n) (ha : AgreeOn (UserInstr.ReadSet i) n m) :
    UserInstr.Prefix.Variant i t u := by
  refine ⟨u.external.status,u.external.ram,es,fun p hp => (rep.bytes p (ha p hp).symm).symm,?_⟩
  have bus : u.external = {t.external with status := u.external.status, ram := u.external.ram} := by
    change u.external = ⟨u.external.ram,u.external.status,t.external.writesRev,t.external.storesRev⟩
    rw [rep.uart,rep.stores]
  exact rep.cpu.symm.trans (by rw [rep.trace, bus]; rfl)

theorem variantStore (v : UserInstr.Prefix.Variant i s z) (hc : Confined i ops) :
    UserInstr.Prefix.Variant i (afterStore s ops) (afterStore z ops) := by
  obtain ⟨st,m,ev,ha,rfl⟩ := v
  exact variantReplay (hc.replay s st m ev) ha

theorem Confined.protectedFrame (hc : Confined i ops) (b : Uart.Bus) :
    Frame UserState.Protected b.ram (storeBytes ops b).ram :=
  (hc.frame b).mono fun _ hp mem => hp.off_write i (.inl mem)

variable [inst : Bindings]

theorem AccessState.transfer (a : AccessState inst i s)
    (eq : fixedPart t = fixedPart s) (ram : t.external.ram = s.external.ram) :
    AccessState inst i t :=
  ⟨a.hardware.transfer eq (by rw [ram]; exact Frame.refl _),
    ram.symm ▸ a.holes,ram.symm ▸ a.backed⟩

theorem AccessState.after (a : AccessState inst i s) (k : Nat) :
    AccessState inst i (afterFetches s k) := a.transfer rfl rfl

theorem AccessState.load (a : AccessState inst i s) :
    AccessState inst i (dataAccess s "load") := a.transfer rfl rfl

theorem AccessState.next (a : AccessState inst i s) (ip : Addr) :
    AccessState inst i {s with Next_IP := ip} := a.transfer rfl rfl

theorem AccessState.update (a : AccessState inst i s) (eq : fixedPart t = fixedPart s)
    (f : Frame UserState.Protected s.external.ram t.external.ram)
    (backed : UserRun.SlotBacked t.external.ram i) : AccessState inst i t := by
  have pt : Frame BootPT.area s.external.ram t.external.ram := f.mono fun _ hp => .inl hp
  have desc : Frame Descriptors.Area s.external.ram t.external.ram := f.mono fun _ hp => .inr hp
  have h := a.hardware
  have m := h.focus
  have focus : UserState.Focus i t.external.ram :=
    ⟨m.boot.frame pt,m.devices.frame pt,m.tree.frame (pt.mono (UserState.pages_area i)),
     m.installed.frame desc⟩
  have cs : t.CS = s.CS := congrArg (·.CS) eq
  exact ⟨⟨(congrArg (·.CR3) eq).trans h.root,h.machine.transfer eq,focus,
    h.tables.transfer eq desc,cs ▸ h.flat,(congrArg (·.CPL) eq).trans h.cpl,
    (congrArg (·.DR7) eq).trans h.debug⟩,a.holes.keep pt,backed⟩

theorem AccessState.store (a : AccessState inst i s) (hc : Confined i ops) :
    AccessState inst i (afterStore s ops) :=
  a.update rfl (hc.protectedFrame s.external) (hc.backed s.external a.backed)

end Kernel.Proofs.Direct.UserAccess
