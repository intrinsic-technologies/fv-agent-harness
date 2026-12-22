import Kernel.Proofs.IngressIoMemory
import Kernel.Proofs.IngressWrites

namespace Kernel.Proofs.Direct.RunIngress
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Proofs.Checked.Ena
open Service (Both)
open scoped Service
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

openEnaInternals

variable {cfg : Ena.Config} {m n : Ram} {s : Kernel.Proofs.Checked.Ena.Step cfg m} {t : Kernel.Proofs.Checked.Ena.Step cfg n}

def ctrlView (x : ControllerState) : ControllerState :=
  {x with pendingRx := x.pendingRx.map RxCompletion.nonHash,
          rxBacklog := x.rxBacklog.map RxCompletion.nonHash}

structure IoPair (s : Kernel.Proofs.Checked.Ena.Step cfg m) (t : Kernel.Proofs.Checked.Ena.Step cfg n) : Prop where
  dev : s.nic.nonHash = t.nic.nonHash
  tx : s.txFrames = t.txFrames
  mem : IoMemory cfg s.ram t.ram
  log : RxPair.IoMatch s.journal t.journal

namespace IoPair

theorem init {d f : Ena.Device} (dev : d.nonHash = f.nonHash) (mem : IoMemory cfg m n) :
    IoPair (start cfg d m) (start cfg f n) :=
  ⟨dev,rfl,mem,.of_eq rfl⟩

private theorem single {a : Addr} {x y : UInt8} (c : DmaCause) (allow : x = y ∨ IngressHashByte a) :
    RxPair.IoMatch [⟨c,a,x⟩] [⟨c,a,y⟩] := by
  rcases allow with rfl | diff
  · exact .of_eq rfl
  · intro p hp
    have neq : a ≠ p := fun eq => hp (eq ▸ diff)
    exact .inr ⟨by simp [neq],by simp [neq]⟩

theorem bytePair (h : IoPair s t) (addr : Nat) (x y : UInt8) (c : DmaCause)
    (allow : x = y ∨ IngressHashByte (BitVec.ofNat 64 addr)) :
    IoPair (putByte s addr x c) (putByte t addr y c) := by
  dsimp only [putByte]
  split
  · refine ⟨h.dev,h.tx,⟨h.mem.dma,h.mem.bar,?_,?_⟩,?_⟩
    · intro p writable outside
      change peek (PhysicalMemory.write s.ram _ _) p = peek (PhysicalMemory.write t.ram _ _) p
      rw [peek_write,peek_write,h.mem.agree p writable outside]
      split
      · rename_i eq
        exact congrArg some (allow.resolve_right (fun hash => outside (.inr (.inr (eq ▸ hash)))))
      · rfl
    · intro p writable
      change (peek (PhysicalMemory.write s.ram _ _) p).isSome =
        (peek (PhysicalMemory.write t.ram _ _) p).isSome
      rw [peek_write,peek_write]
      split
      · rfl
      · exact h.mem.presence p writable
    · intro p hp
      simp only [Kernel.Proofs.Checked.Ena.Step.journal,List.reverse_cons]
      exact (h.log p hp).append (single c allow p hp)
  · exact h

theorem byte (h : IoPair s t) (a : Nat) (v : UInt8) (c : DmaCause) :
    IoPair (putByte s a v c) (putByte t a v c) :=
  h.bytePair a v v c (.inl rfl)

theorem scalar (h : IoPair s t) (a len v : Nat) (c : DmaCause) :
    IoPair (putField s a len v c) (putField t a len v c) := by
  unfold putField
  exact List.foldl_rel (r := IoPair) h (fun _ _ _ _ h' => h'.byte _ _ _)

theorem bytes (h : IoPair s t) (a : Nat) (bs : ByteArray) (c : DmaCause) :
    IoPair (putBytes s a bs c) (putBytes t a bs c) := by
  unfold putBytes
  exact List.foldl_rel (r := IoPair) h (fun _ _ _ _ h' => h'.byte _ _ _)

theorem reg (h : IoPair s t) (off v : Nat) :
    IoPair (setReg s off v) (setReg t off v) := h.scalar _ _ _ _

theorem fetched (h : IoPair s t) (frame : ByteArray) :
    IoPair {s with txFrames := frame :: s.txFrames} {t with txFrames := frame :: t.txFrames} :=
  ⟨h.dev,congrArg (List.cons frame) h.tx,h.mem,h.log⟩

theorem device (h : IoPair s t) (d : Ena.Device) :
    IoPair {s with nic := d} {t with nic := d} :=
  ⟨rfl,h.tx,h.mem,h.log⟩

theorem ctrlEq (h : IoPair s t) : ctrlView s.nic.ctrl = ctrlView t.nic.ctrl :=
  congrArg Ena.Device.ctrl h.dev

theorem ctrlPair (h : IoPair s t) {x y : ControllerState} (eq : ctrlView x = ctrlView y) :
    IoPair (withCtrl s x) (withCtrl t y) := by
  refine ⟨?_,h.tx,h.mem,h.log⟩
  change {s.nic.nonHash with ctrl := ctrlView x} = {t.nic.nonHash with ctrl := ctrlView y}
  rw [h.dev,eq]

theorem ctrl (h : IoPair s t) (f : ControllerState → ControllerState)
    (same : ∀ u, ctrlView (f u) = f (ctrlView u)) :
    IoPair (withCtrl s (f s.nic.ctrl)) (withCtrl t (f t.nic.ctrl)) :=
  h.ctrlPair (by rw [same,same,h.ctrlEq])

theorem setQueue (h : IoPair s t) (tx : Bool) (q : IoQueue) :
    IoPair (withQueue s tx q) (withQueue t tx q) := by
  refine ⟨?_,h.tx,h.mem,h.log⟩
  cases tx
  · exact congrArg (fun d => {d with rx := some q}) h.dev
  · exact congrArg (fun d => {d with tx := some q}) h.dev

theorem updateHead (h : IoPair s t) (head : Nat) :
    IoPair {s with nic := {s.nic with adminHead := head}}
      {t with nic := {t.nic with adminHead := head}} :=
  ⟨congrArg (fun d => {d with adminHead := head}) h.dev,h.tx,h.mem,h.log⟩

theorem dropTx (h : IoPair s t) :
    IoPair {s with nic := {s.nic with tx := none}} {t with nic := {t.nic with tx := none}} :=
  ⟨congrArg (fun d => {d with tx := none}) h.dev,h.tx,h.mem,h.log⟩

theorem branch {p : Prop} [Decidable p]
    {a b : Kernel.Proofs.Checked.Ena.Step cfg m} {c d : Kernel.Proofs.Checked.Ena.Step cfg n}
    (x : IoPair a c) (y : IoPair b d) : IoPair (if p then a else b) (if p then c else d) := by
  split <;> assumption

theorem consumeBoth {f : Kernel.Proofs.Checked.Ena.Step cfg m → Option (Kernel.Proofs.Checked.Ena.Step cfg m)}
    {g : Kernel.Proofs.Checked.Ena.Step cfg n → Option (Kernel.Proofs.Checked.Ena.Step cfg n)}
    (hf : ∀ s t, IoPair s t → Both IoPair (f s) (g t))
    (h : IoPair s t) (k : Nat) : IoPair (consume f s k) (consume g t k) := by
  induction k generalizing s t with
  | zero => exact h
  | succ k ih =>
    rw [consume,consume]
    generalize hx : f s = x
    generalize hy : g t = y
    have r := hf s t h
    rw [hx,hy] at r
    cases r with
    | none => exact h
    | some h' => exact ih h'

theorem resetting (h : IoPair s t) : s.nic.resetting = t.nic.resetting := by
  have eq := congrArg Ena.Device.resetting h.dev
  exact eq

theorem adminHead (h : IoPair s t) : s.nic.adminHead = t.nic.adminHead := by
  have eq := congrArg Ena.Device.adminHead h.dev
  exact eq

theorem txQueue (h : IoPair s t) : s.nic.tx = t.nic.tx := by
  have eq := congrArg Ena.Device.tx h.dev
  exact eq

theorem rxQueue (h : IoPair s t) : s.nic.rx = t.nic.rx := by
  have eq := congrArg Ena.Device.rx h.dev
  exact eq

theorem txFenced (h : IoPair s t) : s.nic.txFenced = t.nic.txFenced := by
  have eq := congrArg Ena.Device.txFenced h.dev
  exact eq

theorem readRequest (h : IoPair s t) : s.nic.ctrl.readRequest = t.nic.ctrl.readRequest := by
  have eq := congrArg ControllerState.readRequest h.ctrlEq
  exact eq

theorem adminTail (h : IoPair s t) : s.nic.ctrl.adminTail = t.nic.ctrl.adminTail := by
  have eq := congrArg ControllerState.adminTail h.ctrlEq
  exact eq

theorem txTail (h : IoPair s t) : s.nic.ctrl.txTail = t.nic.ctrl.txTail := by
  have eq := congrArg ControllerState.txTail h.ctrlEq
  exact eq

theorem rxPool (h : IoPair s t) : s.nic.ctrl.rxPool = t.nic.ctrl.rxPool := by
  have eq := congrArg ControllerState.rxPool h.ctrlEq
  exact eq

theorem pending (h : IoPair s t) :
    s.nic.ctrl.pendingRx.map RxCompletion.nonHash = t.nic.ctrl.pendingRx.map RxCompletion.nonHash := by
  have eq := congrArg ControllerState.pendingRx h.ctrlEq
  exact eq

theorem backlog (h : IoPair s t) :
    s.nic.ctrl.rxBacklog.map RxCompletion.nonHash = t.nic.ctrl.rxBacklog.map RxCompletion.nonHash := by
  have eq := congrArg ControllerState.rxBacklog h.ctrlEq
  exact eq

theorem restore (h : IoPair s t) :
    s.nic = {t.nic with ctrl := {t.nic.ctrl with
      pendingRx := s.nic.ctrl.pendingRx, rxBacklog := s.nic.ctrl.rxBacklog}} := by
  have eq := congrArg (fun d : Ena.Device =>
    {d with ctrl := {d.ctrl with pendingRx := s.nic.ctrl.pendingRx,
                                   rxBacklog := s.nic.ctrl.rxBacklog}}) h.dev
  exact eq

theorem queueEq (h : IoPair s t) (tx : Bool) : queue s.nic tx = queue t.nic tx := by
  simp only [queue,h.txQueue,h.rxQueue]

end IoPair

end Kernel.Proofs.Direct.RunIngress
