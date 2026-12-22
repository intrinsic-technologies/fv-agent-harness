import Kernel.Proofs.CheckedEna

namespace Kernel.Proofs.Direct.RunService
open Kernel.Spec Kernel.Proofs.Checked.Ena
set_option autoImplicit false

def frontier (d : Ena.Device) : Nat :=
  (d.rx.map IoQueue.head).getD 0 + d.ctrl.pendingRx.toList.length + d.ctrl.rxBacklog.length

def waiting (d : Ena.Device) := d.ctrl.pendingRx.toList ++ d.ctrl.rxBacklog

def popped (u : ControllerState) : ControllerState :=
  {u with pendingRx := u.rxBacklog.head?, rxBacklog := u.rxBacklog.drop 1}

def publish (x : Ena.Device) (q : IoQueue) : Ena.Device :=
  {x with ctrl := popped x.ctrl, rx := some {q with head := q.head + 1}}

theorem waiting_publish (x : Ena.Device) (q : IoQueue) :
    waiting (publish x q) = x.ctrl.rxBacklog := by
  dsimp only [waiting,publish,popped]
  cases x.ctrl.rxBacklog <;> rfl

end Kernel.Proofs.Direct.RunService
