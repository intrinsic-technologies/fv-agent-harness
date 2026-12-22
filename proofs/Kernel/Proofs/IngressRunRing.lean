import Kernel.Proofs.IngressRunStages
import Kernel.Proofs.RunServiceHistory

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunIngress
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Proofs.Checked.Ena
open Kernel.Spec.Guarantees.Definitions
open RunService (cqBase Ring Origin Descriptor Payload Whole Ready)
open IngressFilter (run decision)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

variable {w : InitialWorld} {e : PlatformEnv} {rx : Rx} {sig : SignalSchedule}
  {b x y : PlatformState} {k p q : Nat} {f g : ByteArray}
  {I : Invariant} {J : Strengthening} {cs ds : List RxCompletion}
  {c d : RxCompletion}

omit [Kernel.Proofs.NetworkConfig] in
theorem FullOrigin.ofService (source : Origin e sig b k p f) : FullOrigin e sig b k p f := by
  obtain ⟨j,lt,arrival,low,high⟩ := source
  exact ⟨j,⟨lt,low,high⟩,arrival⟩

theorem Pair.queueRank (h : Pair J w e rx sig b k x y)
    {P Q : RunService.History}
    (left : Ring P p cs x.nic.dev x.cpu.external)
    (right : Ring Q q ds y.nic.dev y.cpu.external) :
    p = q ∧ cs.length = ds.length := by
  have eq := congrArg (fun n : NicState => n.dev.rx) h.nic
  change x.nic.dev.rx = y.nic.dev.rx at eq
  rw [left.queue,right.queue] at eq
  have posted : p + 32 = q + 32 := congrArg IoQueue.posted (Option.some.inj eq)
  have head : p + cs.length = q + ds.length := congrArg IoQueue.head (Option.some.inj eq)
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem cq_public (p i : Nat) (off : i < 8 ∨ 12 ≤ i ∧ i < 16) :
    ¬ Excluded (BitVec.ofNat 64 (cqBase p + i)) := by
  have bound : cqBase p + i < 2^64 := by unfold cqBase; omega
  rintro (⟨_,lo,_⟩ | ⟨stack,_⟩ | ⟨_,_,lo,hi⟩)
  · change 0x1610000 ≤ _ at lo
    rw [addr_nat bound] at lo
    unfold cqBase at lo
    omega
  · change _ ∧ (BitVec.ofNat 64 (cqBase p + i)).toNat < 0x1209000 at stack
    rw [addr_nat bound] at stack
    unfold cqBase at stack
    omega
  · change 8 ≤ ((BitVec.ofNat 64 (cqBase p + i)).toNat - 0x1605000) % 16 at lo
    change ((BitVec.ofNat 64 (cqBase p + i)).toNat - 0x1605000) % 16 < 12 at hi
    rw [addr_nat bound] at lo hi
    unfold cqBase at lo hi
    omega

theorem Pair.status (h : Pair J w e rx sig b k x y) (p : Nat) :
    ramReadU32 x.cpu.external (BitVec.ofNat 64 (cqBase p)) =
      ramReadU32 y.cpu.external (BitVec.ofNat 64 (cqBase p)) := by
  have read (i : Nat) (lt : i < 4) :
      ramReadByte x.cpu.external (BitVec.ofNat 64 (cqBase p) + BitVec.ofNat 64 i) =
      ramReadByte y.cpu.external (BitVec.ofNat 64 (cqBase p) + BitVec.ofNat 64 i) := by
    rw [← BitVec.ofNat_add]
    exact congrArg (fun z : Option UInt8 => z.getD 0)
      (h.ram.1 _ (cq_public p i (.inl (by omega))))
  have a := read 0 (by decide)
  rw [show ∀ z : Addr, z + BitVec.ofNat 64 0 = z from fun z => BitVec.add_zero z] at a
  have b : ramReadByte x.cpu.external (BitVec.ofNat 64 (cqBase p) + 1) = _ := read 1 (by decide)
  have c : ramReadByte x.cpu.external (BitVec.ofNat 64 (cqBase p) + 2) = _ := read 2 (by decide)
  have d : ramReadByte x.cpu.external (BitVec.ofNat 64 (cqBase p) + 3) = _ := read 3 (by decide)
  rw [ramReadU32,ramReadU32,a,b,c,d]
  rfl

theorem Pair.ready (h : Pair J w e rx sig b k x y) (p : Nat) :
    Ready x.cpu.external p ↔ Ready y.cpu.external p := by
  unfold Ready RunService.owner
  rw [h.status p]

theorem Pair.whole (h : Pair J w e rx sig b k x y) (p : Nat) :
    Whole x.cpu.external p ↔ Whole y.cpu.external p := by
  unfold Whole
  rw [h.status p]

theorem Pair.descriptor (h : Pair J w e rx sig b k x y) (desc : Descriptor x.cpu.external p c) :
    Descriptor y.cpu.external p c := by
  have field (o n v : Nat) (ok : o+n ≤ 8 ∨ 12 ≤ o ∧ o+n ≤ 16)
      (old : RunService.Field x.cpu.external (cqBase p + o) n v) :
      RunService.Field y.cpu.external (cqBase p + o) n v := by
    intro i lt
    have readable := cq_public p (o+i) (by omega)
    rw [← Nat.add_assoc] at readable
    exact (h.ram.1 _ readable).symm.trans (old i lt)
  exact ⟨field 0 4 _ (by decide) desc.flags,field 4 2 _ (by decide) desc.length,
    field 6 2 _ (by decide) desc.request,field 14 1 _ (by decide) desc.offset⟩

theorem Pair.fields (h : Pair J w e rx sig b k x y)
    (a : Descriptor x.cpu.external p c) (z : Descriptor y.cpu.external p d)
    (ci : c.id < 32) (di : d.id < 32) (cl : c.len ≤ 2048) (dl : d.len ≤ 2048) :
    c.id = d.id ∧ c.len = d.len ∧ c.metadata.offset = d.metadata.offset := by
  obtain ⟨len,id,off⟩ := (h.descriptor a).reads
  obtain ⟨len',id',off'⟩ := z.reads
  have eqi := congrArg UInt16.toNat (id.symm.trans id')
  have eql := congrArg UInt16.toNat (len.symm.trans len')
  change c.id % 65536 = d.id % 65536 at eqi
  change c.len % 65536 = d.len % 65536 at eql
  exact ⟨by omega,by omega,off.symm.trans off'⟩

structure ReadPair (w : InitialWorld) (x y : PlatformState) (p : Nat)
    (c d : RxCompletion) (f g : ByteArray) (whole : Bool) : Prop where
  left : Descriptor x.cpu.external p c
  right : Descriptor y.cpu.external p d
  id : c.id = d.id
  offset : c.metadata.offset = d.metadata.offset
  idBound : c.id < 32
  len : f.size = c.len
  lenRight : g.size = d.len
  size : f.size = g.size
  nonempty : 0 < f.size
  fits : c.metadata.offset.toNat + f.size ≤ 2048
  bytes : Payload x.cpu.external c.id c.metadata.offset.toNat f
  other : Payload y.cpu.external c.id c.metadata.offset.toNat g
  completeLeft : whole = true ↔ Whole x.cpu.external p
  completeRight : whole = true ↔ Whole y.cpu.external p
  visits : (run (effectiveCfg pin w.deviceMac) f).2 = (run (effectiveCfg pin w.deviceMac) g).2
  verdict : decision whole (run (effectiveCfg pin w.deviceMac) f).1 =
    decision whole (run (effectiveCfg pin w.deviceMac) g).1
  copy : decision whole (run (effectiveCfg pin w.deviceMac) f).1 ≠ 0 →
    f = g ∧ accept w f = true

theorem Context.ringRead (h : Context I (Stage J) w e rx sig b k x y)
    (left : Ring (Origin e sig b k) p cs x.nic.dev x.cpu.external)
    (right : Ring (Origin (withRx e rx) sig b k) q ds y.nic.dev y.cpu.external)
    (hit : Ready x.cpu.external p) :
    p = q ∧ ∃ c cs' d ds' f g whole, cs = c :: cs' ∧ ds = d :: ds' ∧
      ReadPair w x y p c d f g whole := by
  have rank := (h.pair.queueRank left right).1
  subst q
  obtain ⟨c,cs',hc,a,ci,pos,cf,f,fl,fb,fo⟩ := left.read hit
  obtain ⟨d,ds',hd,z,di,_,df,g,gl,gb,go⟩ := right.read ((h.pair.ready p).mp hit)
  obtain ⟨id,len,off⟩ := h.pair.fields a z ci di (by omega) (by omega)
  have size : f.size = g.size := fl.trans (len.trans gl.symm)
  let whole := decide ((ramReadU32 x.cpu.external (BitVec.ofNat 64 (cqBase p))).toNat
    &&& 0x0c000000 = 0x0c000000)
  have test : whole = true ↔ Whole x.cpu.external p := by
    simp only [whole,Whole,decide_eq_true_eq]
  have other := test.trans (h.pair.whole p)
  obtain ⟨visits,verdict,copy⟩ := h.rxDecision (p := p) h.pair.extra.history whole size
    (fun ok => .ofService (fo (test.mp ok))) (fun ok => .ofService (go (other.mp ok)))
  rw [← id,← off] at gb
  exact ⟨rfl,c,cs',d,ds',f,g,whole,hc,hd,a,z,id,off,ci,fl,gl,size,by omega,by omega,
    fb,gb,test,other,visits,verdict,copy⟩

end Kernel.Proofs.Direct.RunIngress
