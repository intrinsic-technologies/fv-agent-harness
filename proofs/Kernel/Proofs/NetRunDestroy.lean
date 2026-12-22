import Kernel.Proofs.NicBarRead
import Kernel.Proofs.DmaRun
import Kernel.Proofs.Words

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun.Destroy

open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Proofs.Checked.Ena
open scoped Service
openEnaInternals
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {c : DestroyCommand} {d : Device} {cfg : Ena.Config} {m n : Ram}

def entry (c : DestroyCommand) := enaAqBase + c.index * 64

def header : DestroyCommand → Addr
  | .sq => 0x002000000102000b
  | .cq => 0x0104000c

def byte (c : DestroyCommand) (i : Nat) : UInt8 :=
  if i < 8 then octet (header c) i else 0

def wire (c : DestroyCommand) : ByteArray :=
  ⟨Array.ofFn (fun i : Fin 64 => byte c i.val)⟩

def Bytes (c : DestroyCommand) (m : Ram) : Prop :=
  ∀ i < 64, peek m (BitVec.ofNat 64 (entry c + i)) = some (byte c i)

omit [Kernel.Proofs.NetworkConfig] in
private theorem tabulated {n i : Nat} (f : Fin n → UInt8) (hi : i < n) :
    (ByteArray.mk (Array.ofFn f))[i]! = f ⟨i,hi⟩ := by
  have fit : i < (Array.ofFn f).size := by rw [Array.size_ofFn]; exact hi
  rw [getElem!_pos (ByteArray.mk (Array.ofFn f)) i fit]
  exact Array.getElem_ofFn fit

omit [Kernel.Proofs.NetworkConfig] in
private theorem readTabulated (m : Ram) (a len : Nat) (f : Nat → UInt8)
    (present : ∀ i < len, peek m (BitVec.ofNat 64 (a + i)) = some (f i)) :
    readBytes m a len = some (ByteArray.mk (Array.ofFn (fun i : Fin len => f i.val))) := by
  let data := ByteArray.mk (Array.ofFn (fun i : Fin len => f i.val))
  have size : data.size = len := Array.size_ofFn
  have lookup : ∀ i < data.size, peek m (BitVec.ofNat 64 (a+i)) = some data[i]! := by
    intro i hi
    rw [size] at hi
    exact (present _ hi).trans (congrArg some (tabulated (fun j : Fin len => f j.val) hi).symm)
  have eq := NicBar.readBytes_eq (m := m) (a := a) (data := data) lookup
  rw [size] at eq
  exact eq

omit [Kernel.Proofs.NetworkConfig] in
theorem entry_bound (c : DestroyCommand) :
    0x1601000 ≤ entry c ∧ entry c + 64 ≤ 0x1601800 := by
  cases c <;> decide

omit [Kernel.Proofs.NetworkConfig] in
theorem Bytes.frame (h : Bytes c m) (eq : Frame DmaRun.InputByte m n) :
    Bytes c n := by
  intro i hi
  have := entry_bound c
  have hp : DmaRun.InputByte (BitVec.ofNat 64 (entry c + i)) := by
    apply Or.inl
    rw [addr_nat (by omega)]
    omega
  exact (eq _ hp).trans (h i hi)

theorem Bytes.after {w : InitialWorld} {e : PlatformEnv} {b : PlatformState}
    {sig : SignalSchedule} {k : Nat} {t : BusCpu}
    (h : Bytes c t.external.ram) (boot : Booted pin w e b)
    (step : BusStep e (steppedWith e sig b k) t)
    (targets : let a := steppedWith e sig b k
               DmaRun.ServiceTargets a.nic.cfg a.nic.dev t.external.ram (e.nicInput a.stepNum)) :
    Bytes c (traceWith e sig b (k+1)).cpu.external :=
  h.frame (DmaRun.inputs_after boot step targets)

omit [Kernel.Proofs.NetworkConfig] in
theorem Bytes.read (h : Bytes c m) :
    readBytes m (entry c) 64 = some (wire c) := by
  unfold wire
  exact readTabulated m (entry c) 64 (byte c) h

omit [Kernel.Proofs.NetworkConfig] in
theorem Bytes.word (h : Bytes c m) :
    ramReadU64 m (BitVec.ofNat 64 (entry c)) = header c := by
  apply WordAt.value
  intro i hi
  rw [← BitVec.ofNat_add,h _ (by omega),byte,ite_eq_left hi]

omit [Kernel.Proofs.NetworkConfig] in
theorem Bytes.zero (h : Bytes c m) (i : Fin 56) :
    peek m (BitVec.ofNat 64 (entry c) + 8 + BitVec.ofNat 64 i.val) = some 0 := by
  change peek m (BitVec.ofNat 64 (entry c) + BitVec.ofNat 64 8 + BitVec.ofNat 64 i.val) = some 0
  rw [BitVec.add_assoc,← BitVec.ofNat_add,← BitVec.ofNat_add,h _ (by omega),byte,
    ite_eq_right (by omega)]

structure Pending (c : DestroyCommand) (d : Device) : Prop where
  idle : d.resetting = false
  finished : d.resetFinished = true
  disabled : d.ctrl.disabled = true
  clean : d.ctrl.failed = false
  head : d.adminHead = c.index
  tail : d.ctrl.adminTail = some (c.index + 1)
  sq : d.ctrl.txSqDestroyed = (c == .cq)
  cq : c = .cq → d.ctrl.txCqDestroyed = false

omit [Kernel.Proofs.NetworkConfig] in
private theorem pass {p : Prop} [Decidable p] {k : Unit → Option DestroyCommand}
    (ok : p) (rest : k () = some c) :
    ((guard p : Option Unit) >>= k) = some c := by
  simpa [guard,ok] using rest

omit [Kernel.Proofs.NetworkConfig] in
private theorem selectValue {α : Type} {v : Option α} {x : α}
    {k : α → Option DestroyCommand} (h : v = some x) (rest : k x = some c) :
    (v >>= k) = some c := by
  rw [h]
  exact rest

omit [Kernel.Proofs.NetworkConfig] in
theorem wire_valid (c : DestroyCommand) :
    (field (wire c) 0 8 == (if c == .sq then 0x002000000102000b else 0x0104000c) &&
      ((wire c).extract 8 64).data.all (· == 0)) = true := by
  cases c <;> decide +kernel

omit [Kernel.Proofs.NetworkConfig] in
theorem Pending.owed (h : Pending c d) (dma : cfg.dma = c6iMetalLayout.nicDma)
    (data : Bytes c m) : d.owedDestroy cfg m = some c := by
  dsimp only [Device.owedDestroy]
  refine pass ?_ ?_
  · rw [h.idle,h.finished,h.disabled,h.clean,h.tail,h.head]
    simp
  have run : (do
      guard (cfg.inDma (cfg.dmaBase + 0x1000 + c.index * 64) 64 &&
        cfg.inDma (c.acqEntry cfg) 64)
      let data ← readBytes m (cfg.dmaBase + 0x1000 + c.index * 64) 64
      guard (field data 0 8 == (if c == .sq then 0x002000000102000b else 0x0104000c) &&
        (data.extract 8 64).data.all (· == 0))
      return c) = some c := by
    refine pass ?_ ?_
    · unfold Config.inDma Config.dmaEnd DestroyCommand.acqEntry Config.dmaBase
      rw [dma]
      cases c <;> rfl
    have base : cfg.dmaBase + 0x1000 + c.index * 64 = entry c := by
      rw [Config.dmaBase,dma]
      rfl
    rw [base]
    refine selectValue data.read ?_
    refine pass (wire_valid c) ?_
    rfl
  cases c with
  | sq => rw [h.head,h.sq]; exact run
  | cq => rw [h.head,h.sq,h.cq rfl]; exact run

end Kernel.Proofs.Direct.NetRun.Destroy
