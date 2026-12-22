import Harness.Proofs.ServiceDecodePartsLoop
set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000
namespace JobChannel.HTTPS.Agent.ServiceElf.Decode
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open _root_.JobChannel.Harness
open ToolsArgs (slotSP savedMemory libSpill writePrefix)
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
  {s t u v : X86.State σ} {m m' : σ} {i j k a stop pc : Nat} {x : Word}
  {raw buf bs xs ys : Bytes} {chunks : List Bytes}

variable {P Q : Nat → Prop} {c : Region} {ancestor : X86.State σ} {n l : Nat}
variable {seen : List Bytes} {opt : Option Bytes} {v : Nat}

variable {items : List Item} {item : Item} {num : Nat}

namespace Parts
variable {mode : Bool} {obj addr : Nat} {f : Fields.Index} {expected : Bytes}
variable {tab : Table}

structure Setup (s t ancestor : X86.State σ) (pc : Nat) : Prop extends At s t ancestor pc where
  localOnly : Changed s.external t.external (Spills s 33)

theorem Setup.later (p : Setup s t ancestor pc) (q : Cursor partsCode t u j)
    (bp : gpr u 5 = gpr t 5) (sp : gpr u 4 = gpr t 4) : Setup s u ancestor j :=
  ⟨p.toAt.later q bp sp,q.mem.symm ▸ p.localOnly⟩

theorem Setup.batch (p : Setup s t ancestor pc) (b : Batch ancestor s.external items) :
    Batch ancestor t.external items := by
  have := p.args.depth
  have := p.args.parent.depth
  have := p.args.parent.localNat 480 (by decide)
  have := p.args.above
  exact b.move p.args.parent p.localOnly (by unfold TableAway Spills; intros; omega)
    (by unfold BatchArea Spills; intros; omega)

variable [Separate σ]

theorem Setup.localWrite (p : Setup s t ancestor pc) (k : Nat) (le : k ≤ 144)
    (size : n ≤ 8) : DataWritable t (gpr t 5 + (-BitVec.ofNat 64 k)) n := by
  rw [p.frame]
  have h := p.args.area k le
  exact p.loaded.write (by unfold Area at *; omega)

theorem Setup.store {v : BitVec n} (p : Setup s t ancestor pc)
    (w : PutBlock t u j (frameAt s k) v) (lo : 40+n/8 ≤ k) (hi : k ≤ 144)
    (size : n ≤ 64) (whole : n%8 = 0) :
    Setup s u ancestor j ∧ Changed t.external u.external (SpanAt (frameAt s k) (n/8)) ∧
      memLoad u.external (frameAt s k) n = v := by
  have := p.args.localNat k hi
  have := p.args.depth
  have := p.args.room.2
  have ch : Changed t.external u.external (SpanAt (frameAt s k) (n/8)) := by
    rw [w.mem]; exact change _ _ _ (by omega)
  refine ⟨⟨⟨p.args,w.ready,w.rip,p.wide,p.path.join (walk_one w.next),
    p.delta.trans (ch.widen (by intro l h; left; unfold scratch; unfold SpanAt at h; omega)),
    by rw [w.regs]; exact p.bp,by change gpr u 4 = _; rw [w.regs]; exact p.sp⟩,
    p.localOnly.trans (ch.widen (by unfold Spills SpanAt; intros; omega))⟩,ch,?_⟩
  rw [w.mem]
  exact p.loaded.self (s := t) _ _ (.inr (.inl (by omega))) whole (by omega)

variable [StackModel σ]

theorem enter (h : Binary.Site partsCode s 0x472c) (args : Args s ancestor)
    (small : obj ≤ 65536) (arg : dword s 7 = BitVec.ofNat 32 obj) :
    ∃ t, Setup s t ancestor (if obj = 0 then 0x4784 else 0x4744) ∧
      dword t 7 = BitVec.ofNat 32 obj ∧ gpr t 6 = gpr s 6 ∧ gpr t 3 = gpr s 2 := by
  obtain ⟨a,pa,bp⟩ := partsSave (savedLayout args.room args.loaded args.target partsFound) h
  obtain ⟨b,hb,gb⟩ := x4739 pa.toSite.start
  obtain ⟨c,hc,gc⟩ := x473d hb
  obtain ⟨d,hd,gd,fd⟩ := x4740 hc
  obtain ⟨t,ht,gt⟩ := x4742 hd
  have arg' : dword c 7 = BitVec.ofNat 32 obj := by
    rw [dword,gc,gb]; change (gpr a 7).setWidth 32 = _
    rw [pa.keep 7 (by decide) (by decide)]; exact arg
  rw [fd,arg',show (0 : BitVec 32) = BitVec.ofNat 32 0 from rfl,
    Fields.beq32 (by omega) (by decide)] at ht
  have pt : Setup s t ancestor (if obj == 0 then 0x4784 else 0x4744) := by
    refine ⟨⟨args,ht.ready,ht.rip,h.wide,pa.path.path.join ht.path,?_,?_,?_⟩,?_⟩
    · rw [ht.mem,pa.mem]; exact Changed.refl
    · rw [gt,gd,gc,gb]; exact bp
    · change gpr t 4 = _
      rw [gt,gd,gc,gb]
      change stackPtr a - 104 = _
      rw [pa.sp]
    · rw [ht.mem,pa.mem]
      exact (changeSaved args.room 6 (by decide)).widen (by unfold Spills; intros; omega)
  simp only [beq_iff_eq] at pt
  exact ⟨t,pt,by rw [dword,gt,gd]; exact arg',by rw [gt,gd,gc,gb]; exact pa.keep 6 (by decide) (by decide),
    by rw [gt,gd,gc,gb]; exact pa.keep 2 (by decide) (by decide)⟩

end Parts
end JobChannel.HTTPS.Agent.ServiceElf.Decode
