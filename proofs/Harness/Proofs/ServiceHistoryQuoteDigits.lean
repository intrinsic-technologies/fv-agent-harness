import Harness.Proofs.ServiceHistoryQuoteState

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.History.Machine.Quote
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open ToolsArgs (slotSP libSpill)
open JobChannel.Controller (word word32 natWord32 widen32 shrink32)

variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
  {s t u a b : X86.State σ} {m m' m'' : σ} {x y : Word}
  {P Q : Nat → Prop} {n i j k : Nat} {bs xs ys : Bytes} {c : Region}
variable {stop pc : Nat} {p : Word} {pat raw : Bytes} {r : Option Bytes} {ch : UInt8}

open _root_.JobChannel.Harness

section
omit [Bindings] translation events [MemoryModel σ] [DataModel σ]
private theorem hexTable : ∀ i : Fin 16, (literal "0123456789abcdef")[i.val]'(by
    show i.val < 16; exact i.isLt) = digit i.val := by decide +kernel

theorem high : ∀ b : UInt8, (((((b.toBitVec.setWidth 64).setWidth 32).setWidth 64).setWidth 32
    >>> (4 : Nat)).setWidth 64) = word (b.toNat / 16) := by decide +kernel

theorem low : ∀ b : UInt8, (((b.toBitVec.setWidth 64).setWidth 32 &&& 15).setWidth 64)
    = word (b.toNat % 16) := by decide +kernel

end

theorem oneByte {z : UInt8} {v : BitVec 8} (w : PutBlock t u i x v)
    (e : v = z.toBitVec) : Resident u.external x [z] := by
  subst v
  apply w.bytes (by decide) rfl
  intro j lt
  have h : j = 0 := by simp at lt; omega
  subst j
  exact (by decide +kernel : ∀ b : UInt8, storedByte b.toBitVec 0 = b) z

theorem digitRead (h : Run s t pc stop i raw xs) {r : Reg}
    (index : gpr t r = word n) (small : n < 16) :
    DataReadable t (gpr t r + (gpr t 13 <<< (0 : Nat)) + 0) 1 ∧
    memLoad t.external (gpr t r + (gpr t 13 <<< (0 : Nat)) + 0) 8 = (digit n).toBitVec := by
  have eq : gpr t r + (gpr t 13 <<< (0 : Nat)) + 0 = bump (pcAt 0x291d0) n := by
    rw [index,h.regs.table,wordZero,BitVec.shiftLeft_zero,BitVec.add_comm]; rfl
  have src := h.constants.buffer stringImage.2.2.2
  have lim : n < (literal "0123456789abcdef").length := small
  rw [eq]
  exact ⟨(h.saved.live.source src.data src.range).read _ lim,
    (resident8 src.data n lim).trans (congrArg UInt8.toBitVec (hexTable ⟨n,small⟩))⟩

variable [Separate σ]

theorem spell (h : Run s t 0x2fae stop i raw xs)
    (ch : UInt8) (value : gpr t 0 = ch.toBitVec.setWidth 64) :
    ∃ u, Run s u 0x2fcb stop i raw xs ∧ Resident u.external (slot s 1)
      [92,117,48,48,digit (ch.toNat / 16),digit (ch.toNat % 16)] := by
  have p1 : gpr t 5 + 0xffffffffffffffd1 = slot s 1 := frameOffset h.regs 1
  obtain ⟨a,wa⟩ := at2fae h.toSite (by rw [p1]; exact h.saved.live.write (h.writable 1 4 (by decide)))
  obtain ⟨ha,_⟩ := h.put wa p1 (by decide)
  have bytes : Resident a.external (slot s 1) [92,117,48,48] := by
    rw [← p1]
    exact wa.bytes (by decide) rfl (by
      intro j lt
      exact (by decide +kernel : ∀ k : Fin 4,
        storedByte (0x3030755c#32) k.val = ([92,117,48,48] : Bytes)[k.val]) ⟨j,lt⟩)
  obtain ⟨b,pb,gb⟩ := at2fb5 ha.toSite.start
  obtain ⟨c,pc,gc⟩ := at2fb7 pb
  have rc := ha.toActive.move pc (by rw [gc,gb]; rfl)
  have cc : Run s c 0x2fba stop i raw xs := by
    refine ⟨rc,ha.regs.keep ?_,ha.src,pc.mem.symm ▸ ha.rem⟩
    intro j mem
    have ne := (show ∀ r ∈ preserved, r ≠ 1 by decide) j mem
    rw [gc,gb]; simp only [setReg,ite_eq_right ne]
  have idx : gpr c 1 = word (ch.toNat/16) := by
    rw [gc,dword,gb,dword,wa.regs,value]
    exact high ch
  obtain ⟨read,eq⟩ := digitRead cc idx (by have := ch.toNat_lt; omega)
  obtain ⟨d,pd,gd⟩ := at2fba cc.toSite.start read
  have hd := cc.write pd gd
  have p5 : gpr d 5 + 0xffffffffffffffd5 = slot s 5 := frameOffset hd.regs 5
  obtain ⟨e,we⟩ := at2fbe hd.toSite (by rw [p5]; exact hd.saved.live.write (hd.writable 5 1 (by decide)))
  obtain ⟨he,de⟩ := hd.put we p5 (by decide)
  have left : Resident e.external (slot s 5) [digit (ch.toNat / 16)] := by
    rw [← p5]
    apply oneByte we
    rw [octet,gd,eq]; exact narrow _ _
  have old : Resident e.external (slot s 1) [92,117,48,48] := by
    have pos := h.pos 1 (by decide)
    have right := h.pos 5 (by decide)
    have hi := h.free.2
    exact de.bytes ((pc.join pd).mem.symm ▸ bytes) (by simp; omega)
      (by unfold Span; simp; intros; omega)
  have five : Resident e.external (slot s 1) ([92,117,48,48] ++ [digit (ch.toNat / 16)]) := by
    apply old.append
    rw [slot,← bump_add]; exact left
  have same : gpr e 0 = ch.toBitVec.setWidth 64 := by rw [we.regs,gd,gc,gb,wa.regs]; exact value
  obtain ⟨f,pf,gf⟩ := at2fc1 he.toSite.start
  have hf := he.write pf gf
  have idx' : gpr f 0 = word (ch.toNat%16) := by rw [gf,dword,same]; exact low ch
  obtain ⟨read',eq'⟩ := digitRead hf idx' (by omega)
  obtain ⟨g,pg,gg⟩ := at2fc4 hf.toSite.start read'
  have hg := hf.write pg gg
  have p6 : gpr g 5 + 0xffffffffffffffd6 = slot s 6 := frameOffset hg.regs 6
  obtain ⟨u,wu⟩ := at2fc8 hg.toSite (by rw [p6]; exact hg.saved.live.write (hg.writable 6 1 (by decide)))
  obtain ⟨hu,du⟩ := hg.put wu p6 (by decide)
  have last : Resident u.external (slot s 6) [digit (ch.toNat % 16)] := by
    rw [← p6]
    apply oneByte wu
    rw [octet,gg,eq']; exact narrow _ _
  have saved := du.bytes ((pf.join pg).mem.symm ▸ five)
    (by have := h.pos 1 (by decide); have := h.free.2; simp; omega)
    (by have := h.pos 1 (by decide); have := h.pos 6 (by decide); unfold Span; simp; intros; omega)
  refine ⟨u,hu,saved.append (b := [digit (ch.toNat % 16)]) ?_⟩
  rw [slot,← bump_add]; exact last

end JobChannel.HTTPS.Agent.ServiceElf.History.Machine.Quote
