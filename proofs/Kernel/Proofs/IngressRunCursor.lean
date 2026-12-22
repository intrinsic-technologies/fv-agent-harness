import Kernel.Proofs.IngressRunPacket
import Kernel.Proofs.IngressRunPrivate

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.IngressFilter
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Layout Kernel.Proofs.Checked.Ena
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.PacketFilter
open RunService (Reading Held)
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {D : Addr → Prop} {pc : Addr} {ps : List Addr} {v : View} {Q : View → Prop}
  {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {boot start a c d : PlatformState}
  {i rank : Nat} {pkt : RxCompletion} {live : List RxCompletion} {o r : StepObs}
  {cfg : FilterConfig} {f : ByteArray}

omit [Kernel.Proofs.NetworkConfig] in
theorem Leaf.uncons (h : Leaf D (pc :: ps) v Q) (w : InitialWorld) :
    ∃ op : Form, SlotModel.HighCert.Origin D readOnly v pc op ∧ HighCert.PublicAt w D v op ∧
      v.pc = pc ∧ op.guard v ∧ (∀ q, (op.eval v q).write = .none) ∧
      ∀ q, Leaf D ps ((op.eval v q).apply v) Q := by
  cases h with
  | issue site ip guard nw cont =>
    have origin : SlotModel.HighCert.Origin D readOnly v pc _ := .direct site
    exact ⟨_,origin,(HighCert.Public.direct site.stable).atView origin.stable,ip,guard,nw,cont⟩
  | read site ip src ea cont =>
    have origin : SlotModel.HighCert.Origin D readOnly v pc _ :=
      .memory (site.site src) (fun _ _ _ mem _ => False.elim (List.not_mem_nil mem))
    refine ⟨_,origin,HighCert.Public.atView (fetch_key _ _ _ _ _ _) origin.stable,ip,
      ⟨ea,src.low.bounds,src.low.present⟩,fun _ => rfl,fun _ => ?_⟩
    rw [← ip] at cont
    exact cont

structure Cursor (cfg : FilterConfig) (f : ByteArray) (w : InitialWorld) (e : PlatformEnv)
    (sig : SignalSchedule) (boot start : PlatformState) (rank : Nat) (pkt : RxCompletion)
    (live : List RxCompletion) (ps : List Addr) (i : Nat) (a : PlatformState) : Prop where
  ready : SlotModel.HighCert.Ready w e a
  state : SlotModel.KernelState a
  kept : SlotModel.Kept start a
  data : SlotModel.DataKept start a
  inv : Reading e sig boot rank pkt live i a
  held : Frame (Held pkt) start.cpu.external a.cpu.external
  suffix : ∃ v, Leaf (RxPost.Buffer pkt.id) ps v (Exit cfg f (view start)) ∧
    v.ram = start.cpu.external ∧ HighCert.Matches (RxPost.Buffer pkt.id) v (view a) ∧
    Frame (Resume.StableByte w) v.ram a.cpu.external

namespace Cursor

theorem beginCall (ready : SlotModel.HighCert.Ready w e start) (state : SlotModel.KernelState start)
    (inv : Reading e sig boot rank pkt live i start)
    (code : Leaf (RxPost.Buffer pkt.id) ps (view start) (Exit cfg f (view start))) :
    Cursor cfg f w e sig boot start rank pkt live ps i start :=
  ⟨ready,state,.refl _,.refl _,inv,.refl _,_,code,rfl,.refl _,.refl _⟩

theorem current (h : Cursor cfg f w e sig boot start rank pkt live (pc :: ps) i a) :
    a.cpu.RIP = pc ∧ inText a.cpu.RIP := by
  obtain ⟨v,code,_,mt,_⟩ := h.suffix
  have ip : a.cpu.RIP = pc := mt.pc.trans code.head
  obtain ⟨_,origin,_⟩ := code.uncons w
  exact ⟨ip,ip.symm ▸ origin.bytes.1⟩

theorem finish (h : Cursor cfg f w e sig boot start rank pkt live [] i a) :
    ScheduledExit cfg f w e start a := by
  obtain ⟨v,code,ram,mt,fr⟩ := h.suffix
  cases code with
  | done q =>
    rw [ram] at fr
    exact ⟨h.ready,h.state,h.kept,h.data,fr,q.after mt.direct⟩

theorem resume (h : Cursor cfg f w e sig boot start rank pkt live ps i a)
    (p : SlotModel.KernelPause w e sig i a d c o r) :
    CheckedCall pkt w e sig i a d o ∧ CheckedCall pkt w e sig (i+1) d c r ∧
      Cursor cfg f w e sig boot start rank pkt live ps (i+2) c := by
  obtain ⟨v,code,ram,mt,fr⟩ := h.suffix
  obtain ⟨ready,keep,⟨inv,held⟩,rel⟩ := SlotModel.HighCert.KernelCode.resume p h.ready
    (packetPolicy (boot := boot) (rank := rank) (pkt := pkt) (live := live)
      (m := start.cpu.external)) ⟨h.inv,h.held⟩
  exact ⟨.pause ⟨.enter h.ready p.start (SlotModel.HighCert.phase p),.enter p⟩,
    .pause ⟨.leave h.ready p.start (SlotModel.HighCert.phase p),.leave p⟩,
    ready,p.kernel h.state,h.kept.trans keep,h.data.trans p.data,inv,held,v,code,ram,
    mt.trans rel,fr.trans p.trip.restore.frame⟩

end Cursor
end Kernel.Proofs.Direct.IngressFilter
