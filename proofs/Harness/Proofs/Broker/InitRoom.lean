import Harness.Proofs.Broker.CopyState
import Harness.Proofs.Broker.HeaderCall

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
namespace JobChannel.Broker.Linked
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u : X86.State σ}
namespace Binary

variable [DataModel σ] {img : ByteArray} {code : Region} {i j n lo hi : Nat}
  {origin a b : X86.State σ} {x y : Word} {d data raw : Bytes} {vs : List Word}
variable {key nonce tail : Bytes} {ctx ptr : Word} {α β γ δ : UInt8}

def contextBytes (key nonce : Bytes) :=
  [0,0,0,0] ++ nonce.take 4 ++ key ++ nonce.drop 4

omit [Bindings] in
theorem contextSize (a : key.length = 32) (b : nonce.length = 12) :
    (contextBytes key nonce).length = 48 := by simp [contextBytes,a,b]

theorem ByteSource.higher (r : ByteSource s x raw) (ch : Change s t lo hi)
    (bound : hi ≤ x.toNat) (fit : x.toNat+raw.length ≤ 2^64) : ByteSource t x raw :=
  ⟨fun j lt => ch.read (r.read j lt),ch.higher r.data bound fit⟩

theorem ByteSource.cut (r : ByteSource s x (d++raw)) : ByteSource s (bump x d.length) raw := by
  refine ⟨?_,r.data.tail⟩
  intro j lt
  rw [← bump_add]
  exact r.read _ (by rw [List.length_append]; omega)

theorem ByteSource.take (r : ByteSource s x raw) (n : Nat) : ByteSource s x (raw.take n) :=
  ⟨fun j lt => r.read _ (by rw [List.length_take] at lt; omega),r.data.take n⟩

structure InitRoom (s : X86.State σ) (ctx : Word) : Prop where
  bytes : WritableRange s ctx 48
  counter : DataWritable s ctx 8

theorem InitRoom.move (r : InitRoom s ctx) (ch : Change s t lo hi) : InitRoom t ctx :=
  ⟨r.bytes.move ch,ch.write r.counter⟩

theorem InitRoom.off (r : InitRoom s ctx) (lt : i < 48) :
    (bump ctx i).toNat = ctx.toNat+i := r.bytes.address lt

structure Material (s : X86.State σ) (ctx ptr : Word) (key nonce : Bytes) : Prop where
  keyData : ByteSource s keyBase key
  nonceData : ByteSource s ptr nonce
  keySize : key.length = 32
  nonceSize : nonce.length = 12
  room : InitRoom s ctx
  within : floor ≤ ctx.toNat
  order : ptr.toNat + 12 ≤ ctx.toNat

theorem Material.move (m : Material s ctx ptr key nonce) (ch : Change s t lo hi)
    (after : ctx.toNat ≤ lo) (endAt : lo ≤ 2^64) : Material t ctx ptr key nonce := by
  have keyAt : keyBase.toNat + 32 ≤ floor := by decide
  have := m.within
  have := m.order
  exact ⟨m.keyData.move ch (by rw [m.keySize]; omega) endAt,
    m.nonceData.move ch (by rw [m.nonceSize]; omega) endAt,m.keySize,m.nonceSize,
    m.room.move ch,m.within,m.order⟩

theorem Material.stack (m : Material s ctx ptr key nonce) (ch : Change s t floor hi)
    (above : hi ≤ ptr.toNat) : Material t ctx ptr key nonce := by
  have := m.order
  have := ctx.isLt
  exact ⟨m.keyData.move ch (by rw [m.keySize]; decide) (by decide),
    m.nonceData.higher ch above (by rw [m.nonceSize]; omega),m.keySize,m.nonceSize,
    m.room.move ch,m.within,m.order⟩

end Binary

end JobChannel.Broker.Linked
