import Harness.Proofs.ProcessService.HighUnpackFrame

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000

open scoped JobChannel.HTTPS.Agent.ServiceElf.Transport.DecoderScope

namespace JobChannel.HTTPS.Agent.ServiceElf.Decode.Fields.Certified
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open _root_.JobChannel.Harness
open ToolsArgs (slotSP savedMemory libSpill writePrefix)
open Transport (CertCursor CertWalk CertStep SafeReturn HighStrcmp certMemsetRet)

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [translation : Translate_Linear_To_Physical.Semantics σ]
    [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
    {s t u v : X86.State σ} {i j k stop pc n : Nat} {x : Word}
    {bs xs ys : Bytes} {bits : BitVec 32} {ok : Bool} {ks : List Nat}
    {obj : Nat} {f : Index} {vs : List Member}

structure KeyScan (s t : X86.State σ) (pc i k : Nat) : Prop extends Position s t pc where
  row : dword t 15 = BitVec.ofNat 32 i
  strings : gpr t 14 = decoded
  offset : gpr t 12 = cell i 8
  index : gpr t 3 = BitVec.ofNat 64 k
  name : gpr t 13 = pcAt (keyAt k)

variable [Separate σ] [StackModel σ]

theorem compareKey (cmp : HighStrcmp) (p : KeyScan s t 0x4493 i k) (row : KeyRow s.external i bs) (hk : k < 20) :
    ∃ u, KeyScan s u 0x44a2 i k ∧ Changed t.external u.external (nested s) ∧
      (dword u 0 = 0 ↔ bs = key k) := by
  have addr : gpr t 12 + 0 = cell i 8 := by
    rw [p.offset,show (0 : Word) = 0#64 from rfl,BitVec.add_zero]
  obtain ⟨l,hl,field,left⟩ := (p.toPosition.key row).source
  obtain ⟨a,ha,ga⟩ := x4493 (CertCursor.start p.site)
    (p.loaded.read (addr.symm ▸ cell_area row.small (by decide)))
  rw [addr,show memLoad _ _ 32 = _ from field,u32_widen (by omega)] at ga
  obtain ⟨b,hb,gb⟩ := x4497 ha
  obtain ⟨c,hc,gc⟩ := x449a hb
  have pc := p.toPosition.later hc (by rw [gc,gb,ga]; rfl) (by rw [gc,gb,ga]; rfl)
  obtain ⟨d,w,call⟩ := x449d pc.site pc.pushRoom
  have arg : gpr c 7 = bump decoded l := by rw [gc,gb,BitVec.add_comm,ga]; exact congrArg (fun x => x + BitVec.ofNat 64 l) p.strings
  obtain ⟨u,pu,diff,eq,keep⟩ := pc.compare cmp w call (by decide) (Nat.lt_of_lt_of_le (by decide) p.wide)
    (xs := bs) (by rw [arg,hc.mem]; exact left) (keyName hk) (by rw [gc,gb,ga]; exact p.name)
  rw [hc.mem] at diff
  refine ⟨u,⟨pu,?_,?_,?_,?_,?_⟩,diff,eq⟩
  · rw [dword,keep 15 (by decide),gc,gb,ga]; exact p.row
  · rw [keep 14 (by decide),gc,gb,ga]; exact p.strings
  · rw [keep 12 (by decide),gc,gb,ga]; exact p.offset
  · rw [keep 3 (by decide),gc,gb,ga]; exact p.index
  · rw [keep 13 (by decide),gc,gb,ga]; exact p.name

omit [StackModel σ] in
theorem keyNext (p : KeyScan s t 0x44a6 i k) (hk : k < 20) :
    ∃ u, KeyScan s u (if k+1 = 20 then 0x44b3 else 0x4493) i (k+1) ∧
      u.external = t.external := by
  obtain ⟨a,ha,ga⟩ := x44a6 (CertCursor.start p.site)
  rw [p.index,rowStep] at ga
  obtain ⟨b,hb,gb⟩ := x44a9 ha
  have addr : gpr a 13 = pcAt (keyAt k) := by rw [ga]; exact p.name
  rw [addr,nextKey] at gb
  obtain ⟨c,hc,gc,fc⟩ := x44ad hb
  obtain ⟨d,hd,gd⟩ := x44b1 hc
  have n : gpr b 3 = BitVec.ofNat 64 (k+1) := by rw [gb,ga]; rfl
  have br : (if cond c 5 then 0x4493 else 0x44b3 : Nat) =
      (if k+1 = 20 then 0x44b3 else 0x4493) := by
    rw [fc,n]
    split <;> split
    · next h eq => rw [eq] at h; contradiction
    · rfl
    · rfl
    · next h ne =>
      have eq : (BitVec.ofNat 64 (k+1)) ≠ 0x14 := by
        intro e
        have v := congrArg BitVec.toNat e
        rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at v
        exact ne v
      rw [beq_eq_false_iff_ne.mpr eq] at h
      contradiction
  rw [br] at hd
  have pd := p.toPosition.later hd (by rw [gd,gc,gb,ga]; rfl) (by rw [gd,gc,gb,ga]; rfl)
  refine ⟨d,⟨pd,?_,?_,?_,?_,?_⟩,hd.mem⟩
  · rw [dword,gd,gc,gb,ga]; exact p.row
  · rw [gd,gc,gb,ga]; exact p.strings
  · rw [gd,gc,gb,ga]; exact p.offset
  · rw [gd,gc,n]
  · rw [gd,gc,gb]; rfl

theorem keyLoop (cmp : HighStrcmp) {fuel : Nat} (p : KeyScan s t 0x4493 i k) (row : KeyRow s.external i bs)
    (hk : k < 20) (bound : k + fuel = 20) :
    ∃ u, KeyScan s u (keyPC (search key bs fuel k)) i (search key bs fuel k) ∧
      Changed t.external u.external (nested s) := by
  induction fuel generalizing t k with
  | zero => omega
  | succ fuel ih =>
    obtain ⟨a,pa,d,eq⟩ := compareKey cmp p row hk
    obtain ⟨b,hb,gb,fb⟩ := x44a2 (CertCursor.start pa.site)
    obtain ⟨c,hc,gc⟩ := x44a4 hb
    rw [fb] at hc
    have q : KeyScan s c (if dword a 0 == 0 then 0x4516 else 0x44a6) i k :=
      ⟨pa.toPosition.later hc (by rw [gc,gb]) (by rw [gc,gb]),
        by rw [dword,gc,gb]; exact pa.row,by rw [gc,gb]; exact pa.strings,
        by rw [gc,gb]; exact pa.offset,by rw [gc,gb]; exact pa.index,
        by rw [gc,gb]; exact pa.name⟩
    rw [search]
    by_cases hit : bs = key k
    · rw [eq.mpr hit,beq_self_eq_true] at q
      rw [ite_eq_left hit,keyPC,ite_eq_right (by omega)]
      exact ⟨c,q,hc.mem.symm ▸ d⟩
    rw [ite_eq_right hit]
    rw [beq_eq_false_iff_ne.mpr (fun e => hit (eq.mp e))] at q
    obtain ⟨e,pe,me⟩ := keyNext q hk
    have delta : Changed t.external e.external (nested s) := by rw [me,hc.mem]; exact d
    by_cases endOfKeys : k+1 = 20
    · have : fuel = 0 := by omega
      rw [this,search,keyPC,ite_eq_left endOfKeys]
      rw [ite_eq_left endOfKeys] at pe
      exact ⟨e,pe,delta⟩
    rw [ite_eq_right endOfKeys] at pe
    obtain ⟨u,pu,du⟩ := ih pe (by omega) (by omega)
    exact ⟨u,pu,delta.trans du⟩

structure ExtraScan (s t : X86.State σ) (pc i k : Nat) (bs : Bytes) : Prop extends Position s t pc where
  row : gpr t 3 = cell i 0
  strings : gpr t 14 = decoded
  base : gpr t 12 = pcAt 0x29480
  index : gpr t 15 = BitVec.ofNat 64 (k*28)
  name : CText s.external (gpr t 13) bs

theorem compareExtra (cmp : HighStrcmp) (p : ExtraScan s t 0x44f0 i k bs) (hk : k < 25) :
    ∃ u, ExtraScan s u 0x44fc i k bs ∧ Changed t.external u.external (nested s) ∧
      (dword u 0 = 0 ↔ bs = metadata k) := by
  obtain ⟨a,ha,ga⟩ := x44f0 (CertCursor.start p.site)
  have addr : gpr t 12 + (gpr t 15 <<< (0 : Nat)) + 0 = pcAt (extraAt k) := by
    rw [p.base,p.index,BitVec.shiftLeft_zero,show (0 : Word) = 0#64 from rfl,
      BitVec.add_zero,extraAt,pcAt,pcAt,BitVec.ofNat_add,BitVec.add_assoc]
  rw [addr] at ga
  obtain ⟨b,hb,gb⟩ := x44f4 ha
  have pb := p.toPosition.later hb (by rw [gb,ga]; rfl) (by rw [gb,ga]; rfl)
  obtain ⟨d,w,call⟩ := x44f7 pb.site pb.pushRoom
  obtain ⟨u,pu,diff,eq,keep⟩ := pb.compare cmp w call (by decide) (Nat.lt_of_lt_of_le (by decide) p.wide)
    (xs := bs) (by rw [hb.mem,gb,ga]; exact p.toPosition.text p.name)
    (extraName hk) (by rw [gb,ga]; rfl)
  rw [hb.mem] at diff
  refine ⟨u,⟨pu,?_,?_,?_,?_,?_⟩,diff,eq⟩
  · rw [keep 3 (by decide),gb,ga]; exact p.row
  · rw [keep 14 (by decide),gb,ga]; exact p.strings
  · rw [keep 12 (by decide),gb,ga]; exact p.base
  · rw [keep 15 (by decide),gb,ga]; exact p.index
  · rw [keep 13 (by decide),gb,ga]; exact p.name

omit [StackModel σ] in
theorem extraNext (p : ExtraScan s t 0x4504 i k bs) (hk : k < 25) :
    ∃ u, ExtraScan s u (if k+1 = 25 then 0x4511 else 0x44f0) i (k+1) bs ∧
      u.external = t.external := by
  obtain ⟨a,ha,ga⟩ := x4504 (CertCursor.start p.site)
  have idx : gpr t 15 + 0x1c = BitVec.ofNat 64 ((k+1)*28) := by
    rw [p.index,Nat.add_mul,Nat.one_mul,BitVec.ofNat_add]; rfl
  rw [idx] at ga
  obtain ⟨b,hb,gb,fb⟩ := x4508 ha
  obtain ⟨c,hc,gc⟩ := x450f hb
  have n : gpr a 15 = BitVec.ofNat 64 ((k+1)*28) := by rw [ga]; rfl
  have br : (if cond b 5 then 0x44f0 else 0x4511 : Nat) =
      (if k+1 = 25 then 0x4511 else 0x44f0) := by
    rw [fb,n]
    split <;> split
    · next h eq => rw [eq] at h; contradiction
    · rfl
    · rfl
    · next h ne =>
      have eq : (BitVec.ofNat 64 ((k+1)*28)) ≠ 0x2bc := by
        intro e
        have v := congrArg BitVec.toNat e
        rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at v
        change _ = 700 at v
        omega
      rw [beq_eq_false_iff_ne.mpr eq] at h
      contradiction
  rw [br] at hc
  have pc := p.toPosition.later hc (by rw [gc,gb,ga]; rfl) (by rw [gc,gb,ga]; rfl)
  refine ⟨c,⟨pc,?_,?_,?_,?_,?_⟩,hc.mem⟩
  · rw [gc,gb,ga]; exact p.row
  · rw [gc,gb,ga]; exact p.strings
  · rw [gc,gb,ga]; exact p.base
  · rw [gc,gb,n]
  · rw [gc,gb,ga]; exact p.name

theorem extraLoop (cmp : HighStrcmp) {fuel : Nat} (p : ExtraScan s t 0x44f0 i k bs)
    (hk : k < 25) (bound : k + fuel = 25) :
    ∃ u, ExtraScan s u (extraPC (search metadata bs fuel k)) i (search metadata bs fuel k) bs ∧
      Changed t.external u.external (nested s) := by
  induction fuel generalizing t k with
  | zero => omega
  | succ fuel ih =>
    obtain ⟨a,pa,d,eq⟩ := compareExtra cmp p hk
    obtain ⟨b,hb,gb,fb⟩ := x44fc (CertCursor.start pa.site)
    obtain ⟨c,hc,gc⟩ := x44fe hb
    rw [fb] at hc
    have q : ExtraScan s c (if dword a 0 == 0 then 0x4595 else 0x4504) i k bs :=
      ⟨pa.toPosition.later hc (by rw [gc,gb]) (by rw [gc,gb]),
        by rw [gc,gb]; exact pa.row,by rw [gc,gb]; exact pa.strings,
        by rw [gc,gb]; exact pa.base,by rw [gc,gb]; exact pa.index,
        by rw [gc,gb]; exact pa.name⟩
    rw [search]
    by_cases hit : bs = metadata k
    · rw [eq.mpr hit,beq_self_eq_true] at q
      rw [ite_eq_left hit,extraPC,ite_eq_right (by omega)]
      exact ⟨c,q,hc.mem.symm ▸ d⟩
    rw [ite_eq_right hit]
    rw [beq_eq_false_iff_ne.mpr (fun e => hit (eq.mp e))] at q
    obtain ⟨e,pe,me⟩ := extraNext q hk
    have delta : Changed t.external e.external (nested s) := by rw [me,hc.mem]; exact d
    by_cases endOfTable : k+1 = 25
    · have : fuel = 0 := by omega
      rw [this,search,extraPC,ite_eq_left endOfTable]
      rw [ite_eq_left endOfTable] at pe
      exact ⟨e,pe,delta⟩
    rw [ite_eq_right endOfTable] at pe
    obtain ⟨u,pu,du⟩ := ih pe (by omega) (by omega)
    exact ⟨u,pu,delta.trans du⟩

end JobChannel.HTTPS.Agent.ServiceElf.Decode.Fields.Certified
