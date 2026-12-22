import Kernel.Proofs.UserMapRunPage
import Kernel.Proofs.HighCertCopies
import Kernel.Proofs.HighCertPublic
import Kernel.Proofs.UserRunFrame
import Kernel.Proofs.UserStateRegion

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.UserMap
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {s : Fin 16} {va sp ret : Addr} {x y z : View} {D : Addr → Prop}

omit [Kernel.Proofs.NetworkConfig] in
theorem Small.frame_byte (h : Small va) (s : Fin 16) {p : Addr}
    (hp : Window (frameBase s va).toNat 4096 p) : (c6iMetalLayout.slotRange s).contains p :=
  ⟨Nat.le_trans (h.frame_inside s).2.1 hp.1,Nat.lt_of_lt_of_le hp.2 (h.frame_inside s).2.2⟩

def mapJournal (s : Fin 16) (va : Addr) :=
  HighCert.FillJournal (frameBase s va) 4096 0

omit [Kernel.Proofs.NetworkConfig] in
theorem Small.protects (h : Small va) (s : Fin 16) (hw : valid w) :
    HighCert.Protects w (mapJournal s va) := by
  rintro _ _ ⟨k,hk,rfl,rfl⟩ fixed
  apply (UserRun.fixed_away (i := s) hw fixed).1
  apply h.frame_byte s
  have := h.frame_hi s
  unfold Window bump
  rw [addr_sum _ _ (by omega)]
  omega

structure LivePage (w : InitialWorld) (s : Fin 16) (va stack ret : Addr) (x z : View) : Prop where
  pc : z.pc = ret
  sp : z.regs[4] = stack + 8
  result : z.regs[0] = 0
  regs : KeepsRegs [0,1,2,4,6,7,8] x.regs z.regs
  mapped : Mapped z.ram s va
  tree : UserState.Tree z.ram s
  prior : ∀ v, Small v → Mapped x.ram s v → Mapped z.ram s v
  image : UserState.Image x.ram → UserState.Image z.ram
  layout : LayoutWords z.ram
  back : UserRun.SlotBacked z.ram s
  count : memLoad z.ram (countAddr s) 64 = if memLoad x.ram (pte s va) 64 = 0 then
    memLoad x.ram (countAddr s) 64 + 1 else memLoad x.ram (countAddr s) 64
  fresh : memLoad x.ram (pte s va) 64 = 0 → Bytes z.ram (frameBase s va).toNat 4096 (fun _ => 0)
  existing : memLoad x.ram (pte s va) 64 ≠ 0 →
    Frame (fun p => Resume.StableByte w p ∧ ¬ Window (bottom stack).toNat 56 p) x.ram z.ram
  frame : Frame (fun p => Resume.StableByte w p ∧ offMap s va stack p) x.ram z.ram
  keep : HighCert.Backing x.ram z.ram

omit [Kernel.Proofs.NetworkConfig] in
theorem MapPost.actual (post : MapPost s va sp ret x y) (small : Small va)
    (rel : HighCert.Matches D y z) (hf : Frame (Resume.StableByte w) y.ram z.ram)
    (keep : HighCert.Backing x.ram z.ram) (desc : Descriptors.Installed z.ram) :
    LivePage w s va sp ret x z := by
  have pages : Frame BootPT.area y.ram z.ram :=
    rel.direct.mem.mono fun _ p => Direct.Inputs.tables p
  have target := pages.mono (UserState.pages_area s)
  have slot : Frame (c6iMetalLayout.slotRange s).contains y.ram z.ram := by
    apply rel.mem.mono
    intro p hp
    have high := UserState.slot_high hp
    exact .inr ⟨by omega,high.2⟩
  have cnt : Inside Inputs (countAddr s) 8 := (count_workspace s).mono fun _ => .inl
  refine ⟨rel.pc.trans post.pc,by rw [rel.regs,post.sp],by rw [rel.regs,post.result],
    by rw [rel.regs]; exact post.regs,post.mapped.frame small target,post.tree.frame target,
    fun v hv old => (post.prior v hv old).frame hv target,?_,?_,post.back.frame slot,
    (rel.direct.mem.load cnt).trans post.count,?_,?_,?_,keep⟩
  · intro old
    have im := post.image old
    exact ⟨im.boot.frame pages,im.devices.frame pages,
      fun t => (im.slots t).frame (pages.mono (UserState.pages_area t)),desc⟩
  · apply post.layout.frame
    apply rel.direct.mem.mono
    intro p hp
    right; right; left
    unfold layoutArea Window at hp
    unfold inData
    omega
  · exact fun hole => (post.fresh hole).frame slot
      (by have := small.frame_hi s; omega) fun _ hp => small.frame_byte s hp
  · exact fun yes => Frame.trans ((post.existing yes).mono fun _ hp => hp.2)
      (hf.mono fun _ hp => hp.1)
  · exact Frame.trans (post.frame.mono fun _ hp => hp.2) (hf.mono fun _ hp => hp.1)

end Kernel.Proofs.Direct.UserMap
