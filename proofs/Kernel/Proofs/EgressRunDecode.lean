import Kernel.Proofs.EgressRunDebt
import Kernel.Proofs.EgressRunDescriptor
import X86Proofs.Refine.Lemma.Masks

namespace Kernel.Proofs.Direct.EgressRun
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Proofs.Checked.Ena
open scoped Service
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

openEnaInternals

def wire (p n : Nat) : ByteArray :=
  ⟨#[n.toUInt8, (n / 256).toUInt8, 0, (0x1c + (1 - p / 256 % 2)).toUInt8,
     0, 0, 0, 0, 0, 0, 0x62, 1, 0, 0, 0, 0]⟩

theorem wire_control (p n : Nat) (len : n ≤ 1514) :
    field (wire p n) 0 4 = 0x1c000000 + phase p 256 * 0x1000000 + n := by
  change n % 256 + 256 * (n / 256 % 256 + 256 *
    (0 + 256 * ((0x1c + (1 - p / 256 % 2)) % 256 + 256 * 0))) =
      0x1c000000 + (1 - p / 256 % 2) * 0x1000000 + n
  omega

theorem wire_flags (p n : Nat) (len : n ≤ 1514) :
    field (wire p n) 0 4 &&& 0xffc00000 = 0x1c000000 + phase p 256 * 0x1000000 := by
  rw [wire_control p n len, X86Proofs.Refine.Masks.and_high _ _ 32 22
    4194304 1024 (by decide) (by decide) (by decide) (by decide)]
  unfold phase
  omega

theorem wire_length (p n : Nat) (len : n ≤ 1514) : field (wire p n) 0 4 % 65536 = n := by
  rw [wire_control p n len]
  omega

theorem wire_id (p n : Nat) (len : n ≤ 1514) :
    field (wire p n) 0 4 / 65536 % 64 * 1024 + field (wire p n) 4 4 / 2 ^ 22 = 0 := by
  rw [wire_control p n len, show field (wire p n) 4 4 = 0 from rfl]
  omega

theorem wire_buffer (p n : Nat) : field (wire p n) 8 6 = enaTxBufBase := by
  change 0 + 256 * (0 + 256 * (0x62 + 256 * (1 + 256 * (0 + 256 * (0 + 256 * 0))))) =
    enaTxBufBase
  decide

variable {cfg : Ena.Config} {d : Ena.Device} {q : IoQueue} {m : Ram}
  {c : PlatformState} {p : Nat} {f : ByteArray}

private theorem rings (dma : cfg.dma = c6iMetalLayout.nicDma) :
    ringValid cfg enaTxSqBase 256 16 = true ∧ ringValid cfg enaTxCqBase 256 8 = true := by
  unfold ringValid Ena.Config.inDma Ena.Config.dmaEnd Ena.Config.dmaBase
  rw [dma]
  decide

private theorem buffer (dma : cfg.dma = c6iMetalLayout.nicDma) {n : Nat} (len : n ≤ 1514) :
    cfg.inDma enaTxBufBase n = true := by
  simp only [Ena.Config.inDma, Ena.Config.dmaEnd, Ena.Config.dmaBase, dma,
    Bool.and_eq_true, decide_eq_true_eq]
  change 0x1600000 ≤ 0x1620000 ∧ 0x1620000 + n ≤ 0x1a00000
  omega

private theorem pass {α : Type} {p : Prop} [Decidable p] {g : Unit → Option α}
    {x : α} (hp : p) (hg : g () = some x) : ((guard p : Option Unit) >>= g) = some x := by
  simp [guard,hp,hg]

theorem decode (dma : cfg.dma = c6iMetalLayout.nicDma) (_empty : d.ctrl.txPending = [])
    (sq : q.sqBase = some enaTxSqBase) (cq : q.cqBase = enaTxCqBase)
    (depth : q.depth = 256) (head : q.head = p)
    (lo : 0 < f.size) (hi : f.size ≤ 1514)
    (descriptor : readBytes m (enaTxSqBase + 16 * (p % 256)) 16 = some (wire p f.size))
    (payload : readBytes m enaTxBufBase f.size = some f) :
    readTx cfg d m q = some (0,f) := by
  have addr : ringEntry enaTxSqBase 256 16 p = enaTxSqBase + 16 * (p % 256) := by
    unfold ringEntry
    rw [Nat.mul_comm]
  have metaZero : field (wire p f.size) 4 4 = 0 := rfl
  have reserved : field (wire p f.size) 14 2 = 0 := rfl
  dsimp only [readTx]
  refine Option.bind_eq_some_iff.mpr ⟨_,sq,?_⟩
  refine pass ?_ ?_
  · rw [cq,depth,(rings dma).1,(rings dma).2]
    rfl
  rw [depth,head,addr]
  refine Option.bind_eq_some_iff.mpr ⟨_,descriptor,?_⟩
  rw [wire_length p f.size hi, wire_id p f.size hi, wire_buffer]
  refine pass ?_ ?_
  · rw [wire_flags p f.size hi, metaZero, reserved, buffer dma hi]
    simp [lo]
  exact Option.bind_eq_some_iff.mpr ⟨f,payload,rfl⟩

theorem waiting_of_wire (dma : c.nic.cfg.dma = c6iMetalLayout.nicDma)
    (tx : c.nic.dev.tx = some q) (sq : q.sqBase = some enaTxSqBase)
    (cq : q.cqBase = enaTxCqBase) (depth : q.depth = 256) (head : q.head = p)
    (enabled : c.nic.dev.ctrl.txSqDestroyed = false)
    (tail : c.nic.dev.ctrl.txTail = some ((p + 1) % 65536))
    (pending : c.nic.dev.ctrl.txPending = []) (completed : c.nic.dev.ctrl.txCompleted = p)
    (lo : 0 < f.size) (hi : f.size ≤ 1514)
    (descriptor : readBytes c.cpu.external (enaTxSqBase + 16 * (p % 256)) 16 =
      some (wire p f.size))
    (payload : readBytes c.cpu.external enaTxBufBase f.size = some f) :
    Waiting c p 0 f :=
  ⟨⟨q,tx,head,sq,depth,decode dma pending sq cq depth head lo hi descriptor payload⟩,
    enabled,tail,pending,completed,_,descriptor,(wire_buffer p f.size).trans (by decide)⟩

end Kernel.Proofs.Direct.EgressRun
