import Kernel.Proofs.DwordCompareWriteHandler

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.DwordCompare.Write
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.PrepCopy
open Kernel.Proofs.Direct.FsRun (Records RuntimeTables SameChannels)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {i p : Fin 16} {s ret v : Addr}
  {x y z : View} {b c : PlatformState} {m r : Ram}

def visible (w : InitialWorld) (a : Addr) :=
  Direct.HighCert.Support (fun _ => False) a ∨ Resume.StableByte w a

omit [Kernel.Proofs.NetworkConfig] in
theorem recorded {a : Addr} (w : InitialWorld) (h : Records a) : visible w a :=
  .inl (Direct.HighCert.Support.inputs _ (Direct.FsRun.Records.input h))

omit [Kernel.Proofs.NetworkConfig] in
theorem mergeFrame (rel : HighCert.Matches (fun _ => False) y z)
    (stable : Frame (Resume.StableByte w) y.ram z.ram) {P : Addr → Prop}
    (fr : Frame P m y.ram) : Frame (fun a => visible w a ∧ P a) m z.ram := by
  rintro a ⟨h,hp⟩
  exact (h.elim (rel.mem a) (stable a)).trans (fr a hp)

omit [Kernel.Proofs.NetworkConfig] in
theorem RingBytes.transfer (h : RingBytes x i p m) (fr : Frame Records m r) :
    RingBytes x i p r := by
  intro j hj
  obtain ⟨a,hit,byte⟩ := h j hj
  refine ⟨a,hit,Eq.trans (fr _ ?_) byte⟩
  unfold Records
  rw [Pipe.ring_nat,Pipe.data_nat]
  omega

structure Sent (w : InitialWorld) (x : View) (i p : Fin 16) (s ret : Addr) (z : View) : Prop where
  out : ABI x (s+80) ret (size x) z
  frame : Frame (fun a => visible w a ∧ buffered x s a ∧ Pipe.outsideWrite p a) x.ram z.ram
  fixed : Frame (Window (Pipe.base p).toNat 16) x.ram z.ram
  head : Pipe.head z.ram p = Pipe.head x.ram p
  progress : (Pipe.count z.ram p).toNat = (Pipe.count x.ram p).toNat + count x.regs[1]
  bound : (Pipe.count z.ram p).toNat ≤ 4096
  copied : RingBytes x i p z.ram

omit [Kernel.Proofs.NetworkConfig] in
theorem PipeDone.sent (q : PipeDone x i p s ret y)
    (rel : HighCert.Matches (fun _ => False) y (view c))
    (stable : Frame (Resume.StableByte w) y.ram c.cpu.external)
    (keep : Direct.HighCert.Backing x.ram c.cpu.external) : Sent w x i p s ret (view c) := by
  have fr := recordsMatch rel
  have head : Pipe.head c.cpu.external p = Pipe.head y.ram p :=
    rel.direct.mem.load (n := 32) ((Pipe.head_inside p).mono fun _ => Workspace.input)
  have num : Pipe.count (view c).ram p = Pipe.count y.ram p :=
    rel.direct.mem.load (n := 32) ((Pipe.count_inside p).mono fun _ => Workspace.input)
  refine ⟨q.out.transfer rel keep,mergeFrame rel stable q.frame,q.fixed.trans (fr.mono ?_),
    head.trans q.head,by rw [num]; exact q.progress,by rw [num]; exact q.bound,
    q.copied.transfer fr⟩
  intro a ha
  have addr : (Pipe.base p).toNat = 0x212960 + 0x1018*p.val := Direct.FsRun.pipe_nat p.isLt
  unfold Window at ha
  unfold Records
  omega

inductive LowOutcome (w : InitialWorld) (x : View) (i : Fin 16) (s ret : Addr) (z : View) : Prop
  | stop (v : Addr) (val : v = ebadf ∨ v = epipe ∨ v = 0 ∨ v = block)
      (out : ABI x (s+80) ret v z)
      (fr : Frame (fun a => visible w a ∧ ¬ Window (s+80).toNat 24 a) x.ram z.ram)
  | fail (bad : result x i ≠ 0) (out : ABI x (s+80) ret fault z)
      (fr : Frame (fun a => visible w a ∧ ¬ spill s a) x.ram z.ram)
  | pipe (p : Fin 16) (live : PipePath i (s+80) ret x p)
      (some : readers x.ram p ≠ 0) (pos : 0 < count x.regs[1]) (room : fits x p)
      (ok : result x i = 0) (q : Sent w x i p s ret z)

theorem Arrived.lowOutcome (a : Arrived w e b (LowReturn (view b) i s ret) c) :
    LowOutcome w (view b) i s ret (view c) := by
  obtain ⟨y,q,rel,stable⟩ := a.result.2.2.2.2
  cases q with
  | stop v val q =>
    exact .stop v val (q.toReturned.abi.transfer rel a.keep) (mergeFrame rel stable q.frame)
  | fail bad q => exact .fail bad (q.out.transfer rel a.keep) (mergeFrame rel stable q.frame)
  | pipe p live some pos room ok q =>
    exact .pipe p live some pos room ok (q.sent rel stable a.keep)

omit [Kernel.Proofs.NetworkConfig] in
theorem LowOutcome.abi (h : LowOutcome w x i s ret z) : ∃ v, ABI x (s+80) ret v z := by
  cases h with
  | stop v _ q _ => exact ⟨v,q⟩
  | fail _ q _ => exact ⟨_,q⟩
  | pipe _ _ _ _ _ _ q => exact ⟨_,q.out⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem Sent.records (q : Sent w x i p s ret z) (area : CopyArea s) :
    Frame (fun a => Records a ∧ Pipe.outsideWrite p a) x.ram z.ram :=
  q.frame.mono fun _ h => ⟨recorded w h.1,area.meta x h.1.2,h.2⟩

def undisturbed (x : View) (s : Addr) (a : Addr) :=
  buffered x s a ∧ ¬ Window 0x212960 (4120*16) a

omit [Kernel.Proofs.NetworkConfig] in
theorem LowOutcome.frame (h : LowOutcome w x i s ret z) (area : CopyArea s) :
    Frame (fun a => visible w a ∧ undisturbed x s a) x.ram z.ram := by
  have := area.top
  have := area.lower
  cases h with
  | stop _ _ _ fr =>
    apply fr.mono
    rintro a ⟨seen,⟨stack,_⟩,_⟩
    exact ⟨seen,by unfold spill Window at stack; unfold Window; omega⟩
  | fail _ _ fr => exact fr.mono fun _ h => ⟨h.1,h.2.1.1⟩
  | pipe p _ _ _ _ _ q =>
    apply q.frame.mono
    rintro a ⟨seen,buf,low⟩
    refine ⟨seen,buf,?_⟩
    unfold Pipe.outsideWrite Window
    unfold Window at low
    rw [Pipe.data_nat,Pipe.count_nat]
    omega

end Kernel.Proofs.Direct.SlotModel.DwordCompare.Write
