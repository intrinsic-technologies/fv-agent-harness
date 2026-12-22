import Harness.Proofs.Controller.AppendIndex
import Harness.Proofs.Controller.AppendStores

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
namespace JobChannel.Controller
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u : X86.State σ}

variable {img : ByteArray} {code : Region} {i j n k lo hi pos : Nat}
  {origin a b root : X86.State σ} {x y v : Word} {d data raw : Bytes} {vs : List Word}
variable [DataModel σ] [Separate σ]

omit [Bindings] translation events [MemoryModel σ] [DataModel σ] [Separate σ] in
theorem requestOffset (h : pos ≤ maxRequest) :
    (bump requestAddr pos).toNat = requestAddr.toNat + pos := by
  apply bumpNat
  change 0x100002010 + pos < 2^64
  unfold maxRequest at h
  omega

theorem copy_byte (file : appendCode.found img)
    (p : Copy img origin x pos raw.length i s) (lt : i < raw.length)
    (fit : pos+raw.length ≤ maxRequest) (src : ByteSource s x raw)
    (dst : Span s (bump requestAddr pos) raw.length) :
    ∃ t, Compiled.ByteStep appendCode s t (bump (bump requestAddr pos) i) raw[i] ∧
      Copy img origin x pos raw.length (i+1) t := by
  have offset := requestOffset (pos := pos) (by omega)
  unfold maxRequest at fit
  have start := p.placed
  rw [appendPc,ite_eq_left lt] at start
  obtain ⟨a,pa,r⟩ := at490 (Compiled.start (start.site file)) (by rw [p.load]; exact src.read _ lt)
  obtain ⟨b,pb,e⟩ := at495 pa
  have addr := p.addr r e (by omega)
  have dw := (dst.move (Binary.Change.still (lo := 0) (hi := 0) pb.mem)).bytes i lt
  obtain ⟨c,w⟩ := at499 pb.toSite (by rw [addr]; exact dw)
  rw [addr] at w
  have index : gpr c 0 = word i := by rw [w.regs,e,r]; exact p.cur
  have length : gpr c 2 = word raw.length := by rw [w.regs,e,r]; exact p.len
  have base : 0x100001000 ≤ (bump (bump requestAddr pos) i).toNat := by
    rw [bumpNat (by have := dst.bound; omega),offset]
    change 0x100001000 ≤ 0x100002010 + pos + i
    omega
  have pc := (start.advance pb).modified w.change base w.ready w.rip
  obtain ⟨t,pt,et⟩ := advance (pc.site file) index length lt (by omega)
  have value : octet b 9 = raw[i].toBitVec := by
    rw [octet,e,r,p.load,resident8 src.data i lt]
    exact octet_wide _
  exact ⟨_,w.pass pb pt (by rw [value]),p.next r e w.regs et (pc.advance pt)⟩

theorem copy (file : appendCode.found img)
    (p : Copy img origin x pos raw.length 0 s)
    (fit : pos+raw.length ≤ maxRequest) (src : ByteSource s x raw)
    (dst : Span s (bump requestAddr pos) raw.length)
    (apart : x.toNat + raw.length ≤ (bump requestAddr pos).toNat ∨
      (bump requestAddr pos).toNat + raw.length ≤ x.toNat ∧ x.toNat+raw.length ≤ 2^64) :
    ∃ t, Compiled.Route appendCode s t ∧ Copy img origin x pos raw.length raw.length t ∧
      Binary.Change s t (bump requestAddr pos).toNat
        ((bump requestAddr pos).toNat + raw.length) ∧ Resident t.external (bump requestAddr pos) raw := by
  apply Compiled.fillAt appendCode raw (Copy img origin x pos raw.length) dst.bound p
  intro i lt a now ch
  refine copy_byte file now lt fit ?_ (dst.move ch)
  rcases apart with below | ⟨above,small⟩
  · exact src.move ch below (Nat.le_of_lt (bump requestAddr pos).isLt)
  · refine ⟨fun j h => ch.read (src.read j h),src.data.kept (Nat.le_refl _) ?_⟩
    intro j hj
    apply ch.other
    right
    rw [bumpNat (x := x) (i := j) (by omega)]
    omega

end JobChannel.Controller
