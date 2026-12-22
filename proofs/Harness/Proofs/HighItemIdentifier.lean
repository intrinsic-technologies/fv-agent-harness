import Harness.Proofs.HighItemFrame
import Harness.Proofs.HighItemCallOps

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000
namespace JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked.ProjectItem
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open _root_.JobChannel.Harness
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
  {s t u : X86.State σ} {m : σ} {i j k pc : Nat} {x : Word}
  {bs xs ys : Bytes}

variable {seen : List Bytes}

variable {items : List Item}

open Transport (SafeReturn CertWalk CertCursor CertStep)

variable {tab : Table} {f : Fields.Index}

variable {ch : UInt8}

variable [Separate σ]

def CharacterResult (s t : X86.State σ) (m : σ) (tab : Table) (seen : List Bytes)
    (items : List Item) (f : Fields.Index) :=
  ∃ u, Calling s u m 0x3c20 tab seen items f ∧ u.external = t.external ∧
    gpr u 1 = gpr t 1 ∧ gpr u 13 = gpr t 13

theorem punctuation (p : Calling s t m 0x3c10 tab seen items f) (value : octet t 0 = ch.toBitVec) :
    if (if ch.toBitVec == 0x5f then true else (ch.toBitVec.setWidth 32 == 0x2d)) then
      CharacterResult s t m tab seen items f
    else ∃ u, InReply s u 0x3fa9 0 ∧ dword u 15 = 0 := by
  obtain ⟨b,hb,gb,fb⟩ := step3c10 (CertCursor.start (p.site callFound))
  obtain ⟨c,hc,gc⟩ := step3c12 hb
  rw [fb,value] at hc
  cases e : (ch.toBitVec == 0x5f) with
  | true =>
    rw [e] at hc
    exact ⟨c,p.later hc (by rw [gc,gb]) (by rw [gc,gb]) (by rw [gc,gb]) (by rw [gc,gb]) (by rw [gc,gb]),hc.mem,by rw [gc,gb],by rw [gc,gb]⟩
  | false =>
    rw [e] at hc
    obtain ⟨d,hd,gd⟩ := step3c14 hc
    have byte : octet c 0 = ch.toBitVec := by rw [octet,gc,gb]; exact value
    rw [byte] at gd
    obtain ⟨r,hr,gr,fr⟩ := step3c17 hd
    obtain ⟨u,hu,gu⟩ := step3c1a hr
    have z : dword d 0 = ch.toBitVec.setWidth 32 := by rw [dword,gd]; exact low32 _
    rw [fr,z] at hu
    have pu := p.later hu (by rw [gu,gr,gd,gc,gb]; rfl) (by rw [gu,gr,gd,gc,gb]; rfl) (by rw [gu,gr,gd,gc,gb]; rfl) (by rw [gu,gr,gd,gc,gb]; rfl) (by rw [gu,gr,gd,gc,gb]; rfl)
    cases test : (ch.toBitVec.setWidth 32 == 0x2d) <;> rw [test] at pu
    · exact ⟨u,pu.toChecked,pu.zero⟩
    · exact ⟨u,pu,hu.mem,by rw [gu,gr,gd,gc,gb]; rfl,by rw [gu,gr,gd,gc,gb]; rfl⟩

theorem alpha (p : Calling s t m 0x3c03 tab seen items f) (value : octet t 0 = ch.toBitVec) :
    if (if !decide (((ch.toBitVec &&& 0xdf) + 0xa5).toNat ≤ ((0xe5 : BitVec 8)).toNat) then true
       else if ch.toBitVec == 0x5f then true else (ch.toBitVec.setWidth 32 == 0x2d)) then
      CharacterResult s t m tab seen items f
    else ∃ u, InReply s u 0x3fa9 0 ∧ dword u 15 = 0 := by
  obtain ⟨b,hb,gb⟩ := step3c03 (CertCursor.start (p.site callFound))
  obtain ⟨c,hc,gc⟩ := step3c05 hb
  have bval : octet b 2 = ch.toBitVec := by rw [octet,gb]; exact (Projection.lowByte _).trans value
  rw [bval] at gc
  obtain ⟨d,hd,gd⟩ := step3c08 hc
  have cval : octet c 2 = ch.toBitVec &&& 0xdf := by
    rw [octet,gc]; exact setWidth_mergeGPR8 _ _
  rw [cval] at gd
  obtain ⟨r,hr,gr,fr⟩ := step3c0b hd
  obtain ⟨u,hu,gu⟩ := step3c0e hr
  have dval : octet d 2 = (ch.toBitVec &&& 0xdf) + 0xa5 := by
    rw [octet,gd]; exact setWidth_mergeGPR8 _ _
  rw [fr,dval] at hu
  have pu := p.later hu (by rw [gu,gr,gd,gc,gb]; rfl) (by rw [gu,gr,gd,gc,gb]; rfl) (by rw [gu,gr,gd,gc,gb]; rfl) (by rw [gu,gr,gd,gc,gb]; rfl) (by rw [gu,gr,gd,gc,gb]; rfl)
  have a1 : gpr u 1 = gpr t 1 := by rw [gu,gr,gd,gc,gb]; rfl
  have a13 : gpr u 13 = gpr t 13 := by rw [gu,gr,gd,gc,gb]; rfl
  cases isAlpha : (!decide (((ch.toBitVec &&& 0xdf) + 0xa5).toNat ≤ ((0xe5 : BitVec 8)).toNat)) with
  | true => rw [isAlpha] at pu; exact ⟨u,pu,hu.mem,a1,a13⟩
  | false =>
    rw [isAlpha] at pu
    have check := punctuation pu (ch := ch) (by rw [octet,gu,gr,gd,gc,gb]; exact value)
    rw [ite_eq_right (by decide : ¬ false = true)]
    by_cases ok : (if ch.toBitVec == 0x5f then true else (ch.toBitVec.setWidth 32 == 0x2d)) = true
    · rw [ite_eq_left ok] at check ⊢
      obtain ⟨v,pv,mem,k1,k13⟩ := check
      exact ⟨v,pv,mem.trans hu.mem,k1.trans a1,k13.trans a13⟩
    · rw [ite_eq_right ok] at check ⊢; exact check

theorem character [StackModel σ] (exit : HighEpilogue)
    (p : Calling s t m 0x3bfb tab seen items f) (value : octet t 0 = ch.toBitVec) :
    if idChar ch then CharacterResult s t m tab seen items f else Reject s := by
  obtain ⟨b,hb,gb⟩ := step3bfb (CertCursor.start (p.site callFound))
  obtain ⟨c,hc,gc,fc⟩ := step3bfe hb
  obtain ⟨u,hu,gu⟩ := step3c01 hc
  have byte : octet b 2 = ch.toBitVec + 0xc6 := by rw [octet,gb]; exact (Projection.shiftByte _).trans (congrArg (· + 0xc6) value)
  rw [fc,byte] at hu
  have pu := p.later hu (by rw [gu,gc,gb]; rfl) (by rw [gu,gc,gb]; rfl) (by rw [gu,gc,gb]; rfl) (by rw [gu,gc,gb]; rfl) (by rw [gu,gc,gb]; rfl)
  rw [Projection.accepted ch]
  cases isNum : (!decide ((ch.toBitVec + 0xc6).toNat ≤ ((0xf5 : BitVec 8)).toNat)) with
  | true => rw [isNum] at pu; exact ⟨u,pu,hu.mem,by rw [gu,gc,gb]; rfl,by rw [gu,gc,gb]; rfl⟩
  | false =>
    rw [isNum] at pu
    have check := alpha pu (ch := ch) (by rw [octet,gu,gc,gb]; exact value)
    rw [ite_eq_right (by decide : ¬ false = true)]
    by_cases ok : (if !decide (((ch.toBitVec &&& 0xdf) + 0xa5).toNat ≤ ((0xe5 : BitVec 8)).toNat) then true else if ch.toBitVec == 0x5f then true else (ch.toBitVec.setWidth 32 == 0x2d)) = true
    · rw [ite_eq_left ok] at check ⊢
      obtain ⟨v,pv,mem,k1,k13⟩ := check
      exact ⟨v,pv,mem.trans hu.mem,by rw [k1,gu,gc,gb]; rfl,by rw [k13,gu,gc,gb]; rfl⟩
    · rw [ite_eq_right ok] at check ⊢
      obtain ⟨v,pv,zero⟩ := check
      exact rejectProjection exit pv zero

variable [StackModel σ]

def Validated (s : X86.State σ) (m : σ) (tab : Table) (seen : List Bytes)
    (items : List Item) (f : Fields.Index) :=
  ∃ u, Calling s u m 0x3c29 tab seen items f ∧ gpr u 13 = BitVec.ofNat 64 (f.get 15)

omit [StackModel σ] in
theorem nextChar (pq : Calling s t m 0x3c20 tab seen items f)
    (name : gpr t 13 = BitVec.ofNat 64 (f.get 15)) (src : CText t.external (gpr t 1) xs) :
    match xs with
    | [] => Validated s m tab seen items f
    | b :: rest => ∃ u, Calling s u m 0x3bfb tab seen items f ∧
        gpr u 13 = BitVec.ofNat 64 (f.get 15) ∧ octet u 0 = b.toBitVec ∧
        CText u.external (gpr u 1) rest := by
  have := src.lo
  have := src.hi
  have loc : gpr t 1 + 0 = gpr t 1 := by exact BitVec.add_zero _
  obtain ⟨b,hb,gb⟩ := step3c20 (CertCursor.start (pq.site callFound)) (by
    rw [loc]; exact pq.loaded.read (.inr (.inr (.inl (by omega)))))
  rw [loc] at gb
  obtain ⟨c,hc,gc⟩ := step3c22 hb
  obtain ⟨d,hd,gd,fd⟩ := step3c25 hc
  obtain ⟨u,hu,gu⟩ := step3c27 hd
  have val : octet c 0 = memLoad t.external (gpr t 1) 8 := by
    rw [octet,gc,gb]; exact setWidth_mergeGPR8 _ _
  rw [fd,val] at hu
  have pu := pq.later hu (by rw [gu,gd,gc,gb]; rfl) (by rw [gu,gd,gc,gb]; rfl) (by rw [gu,gd,gc,gb]; rfl) (by rw [gu,gd,gc,gb]; rfl) (by rw [gu,gd,gc,gb]; rfl)
  have name' : gpr u 13 = BitVec.ofNat 64 (f.get 15) := by rw [gu,gd,gc,gb]; exact name

  cases xs with
  | nil =>
    rw [src.first.mpr rfl,beq_self_eq_true] at pu
    exact ⟨u,pu,name'⟩
  | cons z rest =>
    have ne : memLoad t.external (gpr t 1) 8 ≠ 0 := fun eq => List.cons_ne_nil _ _ (src.first.mp eq)
    rw [beq_eq_false_iff_ne.mpr ne] at pu
    have ubyte : octet u 0 = z.toBitVec := by rw [octet,gu,gd]; exact val.trans (Projection.textByte src)
    have addr : gpr u 1 = gpr t 1 + 1 := by rw [gu,gd,gc,gb]; rfl
    exact ⟨u,pu,name',ubyte,by rw [hu.mem,addr]; exact Projection.textTail src⟩

theorem scanID (exit : HighEpilogue)
    (p : Calling s t m 0x3bfb tab seen items f)
    (name : gpr t 13 = BitVec.ofNat 64 (f.get 15)) (cur : octet t 0 = ch.toBitVec)
    (src : CText t.external (gpr t 1) xs) :
    if (ch :: xs).all idChar then Validated s m tab seen items f else Reject s := by

  induction xs generalizing ch t with
  | nil =>
    have step := character exit p cur
    rw [List.all_cons,List.all_nil,Bool.and_true]
    split at step
    · next ok =>
      rw [ite_eq_left ok]
      obtain ⟨q,pq,mem,ptr,keep⟩ := step
      exact nextChar (xs := []) pq (keep.trans name) (by rw [mem,ptr]; exact src)
    · next bad => rw [ite_eq_right bad]; exact step
  | cons b rest ih =>
    have step := character exit p cur
    rw [List.all_cons]
    cases good : idChar ch with
    | false => rw [good] at step; exact step
    | true =>
      rw [good] at step
      obtain ⟨q,pq,mem,ptr,keep⟩ := step
      obtain ⟨r,pr,name',value,tail⟩ := nextChar (xs := b :: rest) pq (keep.trans name)
        (by rw [mem,ptr]; exact src)
      rw [Bool.true_and]
      exact ih pr name' value tail

theorem validateID (exit : HighEpilogue)
    (p : Calling s t m 0x3bd6 tab seen items f)
    (idx : gpr t 14 = rowIndex (f.get 14)) (name : gpr t 13 = BitVec.ofNat 64 (f.get 15))
    (eq : (tab.row (f.get 14)).string = some xs) (nz : xs ≠ []) :
    if xs.all idChar then Validated s m tab seen items f else Reject s := by
  cases xs with
  | nil => exact False.elim (nz rfl)
  | cons z rest =>
    obtain ⟨l,hl,field,src⟩ := (p.str eq).source
    obtain ⟨b,hb,gb⟩ := step3bd6 (CertCursor.start (p.site callFound))
    obtain ⟨c,hc,gc⟩ := step3bda hb
    have pc := p.later hc (by rw [gc,gb]; rfl) (by rw [gc,gb]; rfl) (by rw [gc,gb]; rfl) (by rw [gc,gb]; rfl) (by rw [gc,gb]; rfl)
    have loc : gpr c 0 + 0 = cell (f.get 14) 12 := by
      rw [gc,gb,p.rows,idx,show (0 : Word) = 0#64 from rfl,BitVec.add_zero,BitVec.add_zero]; rfl
    obtain ⟨d,hd,gd⟩ := step3bde (CertCursor.start (pc.site callFound)) (by
      rw [loc]; exact pc.loaded.read (cell_area (p.small 14) (by decide)))
    rw [loc,hc.mem,show memLoad _ _ 32 = _ from field,u32_widen (by omega)] at gd
    obtain ⟨e,he,ge⟩ := step3be0 hd
    have pe := pc.later he (by rw [ge,gd]; rfl) (by rw [ge,gd]; rfl) (by rw [ge,gd]; rfl) (by rw [ge,gd]; rfl) (by rw [ge,gd]; rfl)
    have ptr : gpr e 1 + (gpr e 0 <<< (0 : Nat)) + 0 = bump decoded l := by
      rw [BitVec.shiftLeft_zero,show (0 : Word) = 0#64 from rfl,BitVec.add_zero,BitVec.add_comm,ge,gd]; rfl
    have := src.lo
    have := src.hi
    obtain ⟨r,hr,gr⟩ := step3be7 (CertCursor.start (pe.site callFound)) (by
      rw [ptr]; exact pe.loaded.read (.inr (.inr (.inl (by omega)))))
    rw [ptr,he.mem,hc.mem] at gr
    obtain ⟨g,hg,gg,fg⟩ := step3bea hr
    obtain ⟨h,hh,gh⟩ := step3bec hg
    have val : octet r 0 = memLoad t.external (bump decoded l) 8 := by
      rw [octet,gr]; exact setWidth_mergeGPR8 _ _
    rw [fg,val,beq_eq_false_iff_ne.mpr (fun hz => nz (src.first.mp hz))] at hh
    obtain ⟨j,hj,gj⟩ := step3bee hh
    obtain ⟨k,hk,gk⟩ := step3bf5 hj
    obtain ⟨u,hu,gu⟩ := step3bf8 hk
    have pu := pe.later hu (by rw [gu,gk,gj,gh,gg,gr]; rfl) (by rw [gu,gk,gj,gh,gg,gr]; rfl) (by rw [gu,gk,gj,gh,gg,gr]; rfl) (by rw [gu,gk,gj,gh,gg,gr]; rfl) (by rw [gu,gk,gj,gh,gg,gr]; rfl)
    have name' : gpr u 13 = BitVec.ofNat 64 (f.get 15) := by
      rw [gu,gk,gj,gh,gg,gr,ge,gd,gc,gb]; exact name
    have byte : octet u 0 = z.toBitVec := by
      rw [octet,gu,gk,gj,gh,gg]; exact val.trans (Projection.textByte src)
    have add : gpr j 1 + gpr j 2 = bump decoded l := by
      rw [BitVec.add_comm,gj,gh,gg,gr,ge,gd]; rfl
    rw [add] at gk
    exact scanID exit pu name' byte (xs := rest) (by rw [hu.mem,he.mem,hc.mem,gu,gk]; exact Projection.textTail src)

end JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked.ProjectItem
