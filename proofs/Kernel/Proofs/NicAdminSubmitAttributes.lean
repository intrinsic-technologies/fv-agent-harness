import Kernel.Proofs.NicAdminSubmitWatch
import Kernel.Proofs.NicAdminMacCopy
import Kernel.Proofs.NicAdminValidate

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicAdmin.Submit
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions Registry FlowCert Kernel.Proofs.Checked.Ena
open scoped Service
openEnaInternals
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {a b x y model : PlatformState} {i j k l : Nat} {o : StepObs}
  {m n : Ram} {s ptr ret : Addr} {cfg : Ena.Config} {d : Ena.Device}

structure AttributeWatch (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (model : PlatformState) (k : Nat) (x : PlatformState) : Prop
    extends Watching w e sig model 1 attributeBytesArray k x where
  active : x.nic.dev.resetting = false
  ready : x.nic.dev.resetFinished = true
  host : x.nic.dev.ctrl.hostSet = true
  phase : AwaitAttributes x.nic.dev ∨ AdminIdle x.nic.dev ∧ x.nic.dev.adminHead = 2
  mac : x.nic.dev.adminHead = 2 → x.nic.dev.ctrl.failed = false →
    MacData x.nic.cfg x.cpu.external

omit [Kernel.Proofs.NetworkConfig] in
private theorem attributeDone (req : AwaitAttributes d) (active : d.resetting = false)
    {u : Ena.Input} (now : u.adminReady = true) :
    let z := afterAttributes d u
    z.resetting = false ∧ z.resetFinished = true ∧ z.ctrl.hostSet = true ∧
      z.ctrl.adminTail = none ∧ z.ctrl.pendingRx = none := by
  dsimp only
  rw [afterAttributes,ite_eq_left now]
  unfold completedDevice
  split <;> exact ⟨active,req.ready,req.host,rfl,req.idle⟩

theorem AttributeWatch.serviced (out : Watching w e sig model 1 attributeBytesArray (k+1) y)
    (edge : Edge e sig k x y o) (early : Early x.nic.dev) (one : x.nic.dev.adminHead = 1)
    (admin : NicAdmin.AdminEdge e sig k x y o)
    (req : AwaitAttributes d) (active : d.resetting = false)
    (post : y.nic.dev = afterAttributes d (e.nicInput x.stepNum)) :
    AttributeWatch w e sig model (k+1) y := by
  by_cases now : (e.nicInput x.stepNum).adminReady = true
  · obtain ⟨run,ready,host,free,empty⟩ := attributeDone req active now
    have two := afterAttributes_head now d
    rw [← post] at run ready host free empty two
    refine ⟨out,run,ready,host,.inr ⟨⟨out.hist.early,by omega,free,empty⟩,two⟩,?_⟩
    intro _ clean
    have nic := (raised_fields (sig k) x).1
    have old : Early (raiseSignal (sig k) x).nic.dev := nic.symm ▸ early
    have dma : x.nic.cfg.dma = c6iMetalLayout.nicDma := by rw [← edge.timing.2.2.1,out.hist.dma]
    have report := old.step edge (by rw [nic,dma]) (by rw [nic,one]; decide)
      (by rw [nic]; exact admin.2.2.1) (by rw [nic]; exact admin.2.1) admin.2.2.2
    rw [nic] at report
    exact (report.reply one two clean).mac
  · rw [afterAttributes,ite_eq_right now] at post
    refine ⟨out,by rw [post,active],by rw [post,req.ready],by rw [post,req.host],
      .inl (post.symm ▸ req),?_⟩
    intro head
    rw [post,req.head] at head
    contradiction

theorem Launched.attributes (out : Launched w e sig model s ptr ret 1 attributeBytesArray i b j y)
    (idle : AdminIdle b.nic.dev) (run : b.nic.dev.resetting = false)
    (req : AwaitAttributes (armAdmin b.nic.dev 2)) : AttributeWatch w e sig model j y := by
  obtain ⟨_,_,d,_,dev,ar,ev,_,sent⟩ := out.sent
  obtain ⟨k,x,o,rfl,fired⟩ := sent.last
  have mac : d.nic.cfg.mac = w.deviceMac := by
    rw [← fired.cfg,← fired.issued.edge.timing.2.2.1,out.hist.mac]
  have running : d.nic.dev.resetting = false := by rw [dev,run]
  have ready : AwaitAttributes (armAdmin d.nic.dev 2) := by rw [dev]; exact req
  have start : AdminIdle d.nic.dev := dev.symm ▸ idle
  have effect := fired.attributes ar mac start running ready
  have same := (fired.early start).1
  exact AttributeWatch.serviced out.watching fired.issued.edge
    (by rw [same]; exact start.early) (by rw [same]; exact ready.head)
    (fired.adminEdge start ready.head rfl ar ev) ready running effect.1

theorem AttributeWatch.pending (pre : AttributeWatch w e sig model k x)
    (req : AwaitAttributes x.nic.dev) (edge : Edge e sig k x y o)
    (chk : PollEdge w e sig k x y o) :
    y.nic.dev = afterAttributes x.nic.dev (e.nicInput x.stepNum) := by
  obtain ⟨r,cpu,fr,bar⟩ := chk.retired pre.hist.dma
  have bytes := pre.bytes.frame (by decide) (fr.mono fun _ hp => .inl hp)
  have nic := (raised_fields (sig k) x).1
  have old : AwaitAttributes (raiseSignal (sig k) x).nic.dev := nic.symm ▸ req
  have effect := old.poll (w := w) edge cpu chk.pre.live.quiet.2.2
    (by rw [nic,pre.hist.dma]) (by rw [nic,pre.hist.mac])
    (by rw [nic]; exact pre.regs.keep bar) bytes
  dsimp only at effect
  rw [nic,(raised_fields (sig k) x).2.2.1] at effect
  exact effect.1

theorem AttributeWatch.step (pre : AttributeWatch w e sig model k x) (hw : valid w)
    (edge : Edge e sig k x y o) (chk : PC.protect (PollEdge w e sig) k x y o) :
    AttributeWatch w e sig model (k+1) y := by
  have small : x.nic.dev.adminHead < 3 := by
    rcases pre.phase with req | ⟨idle,_⟩
    · rw [req.head]; decide
    · exact idle.head
  have out := (pre.toWatching.step hw (by decide) small edge chk).1
  have quiet := chk.1.pre.live.quiet.2.2
  rcases pre.phase with req | ⟨idle,two⟩
  · exact serviced out edge pre.hist.early req.head (pre.toWatching.adminEdge small chk)
      req pre.active
      (pre.pending req edge chk.1)
  · have same := idle.step edge quiet
    refine ⟨out,by rw [same,pre.active],by rw [same,pre.ready],by rw [same,pre.host],
      .inr (by rw [same]; exact ⟨idle,two⟩),?_⟩
    rw [same,edge.timing.2.2.1]
    intro _ clean
    obtain ⟨_,fr,_⟩ := DmaRun.acq_through pre.hist.dma idle.free
      ((Span.zero _ _).snoc edge (chk.1.acq pre.hist.dma)) (.early pre.poll)
    apply (pre.mac two clean).frame
    apply fr.mono
    intro p hp
    change 0x1602060 ≤ p.toNat ∧ p.toNat < 0x1602066 at hp
    change 0x1602000 ≤ p.toNat ∧ p.toNat < 0x1602800
    omega

theorem AttributeWatch.through (pre : AttributeWatch w e sig model k x) (hw : valid w)
    (path : Span e sig (PC.protect (PollEdge w e sig)) k x j y) :
    AttributeWatch w e sig model j y :=
  path.fold (AttributeWatch w e sig model) pre fun _ _ _ _ old edge chk => old.step hw edge chk

omit [Kernel.Proofs.NetworkConfig] in
theorem replySource (data : MacData cfg m) (mac : cfg.mac = w.deviceMac)
    (copy : ∀ j < 64, peek n (0x123fe98 + bump j) = peek m (bump (slot 1) + bump j)) :
    Mac.Copy.Source w n := by
  have payload : LoaderSpan.Contents m (bump (attrSlot + 32)) w.deviceMac.toBytes := by
    rw [← mac]
    exact data
  have loc : ∀ j : Fin 6, 0x123fe98 + bump (32 + j.val) = 0x123feb8 + bump j.val ∧
      bump (slot 1) + bump (32 + j.val) = bump (attrSlot + 32) + bump j.val := by decide +kernel
  intro j
  have src := copy (32+j.val) (by omega)
  rw [(loc j).1,(loc j).2] at src
  have lt : j.val < w.deviceMac.toBytes.size := j.isLt
  unfold MacLog.byte Kernel.Spec.Elf.baByte
  rw [dite_eq_left lt]
  exact src.trans (payload.byte _ lt)

theorem AttributeWatch.accepted (pre : AttributeWatch w e sig model k x)
    (p : DmaRun.Polling 1 x) (ok : Accepted x.cpu.external 0x123fe98 1)
    (copy : ∀ j < 64, peek x.cpu.external (0x123fe98 + bump j) =
      peek x.cpu.external (bump (slot 1) + bump j)) :
    AdminIdle x.nic.dev ∧ x.nic.dev.adminHead = 2 ∧ x.nic.dev.ctrl.failed = false ∧
    MacLog.Prior w (traceWith e sig model) k ∧ Mac.Copy.Source w x.cpu.external := by
  obtain ⟨head,clean,_⟩ := p.accepted (ok.copied fun j hj => copy j (by omega))
  have idle : AdminIdle x.nic.dev := by
    rcases pre.phase with req | ⟨idle,_⟩
    · rw [req.head] at head
      contradiction
    · exact idle
  exact ⟨idle,head,clean,pre.hist.prior head clean,replySource (pre.mac head clean) pre.hist.mac copy⟩

end Kernel.Proofs.Direct.NicAdmin.Submit
