import Harness.Proofs.HighStrcmp
import Harness.Proofs.ProcessService.HighRememberFrame
import Harness.Proofs.ServiceDecodeRememberCount

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000

namespace JobChannel.HTTPS.Agent.ServiceElf.Decode
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open _root_.JobChannel.Harness
open ToolsArgs (slotSP)
open Transport

namespace Checked.Remember
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
  {s t u : X86.State σ} {i j k pc : Nat}
  {bs : Bytes} {seen : List Bytes} {opt : Option Bytes}

structure CheckingId (s t : X86.State σ) (pc i : Nat) : Prop extends Frame s t pc Nowhere where
  value : dword t 3 = BitVec.ofNat 32 i
  zero : dword t 14 = 0
  base : gpr t 12 = values
  idx : gpr t 15 = rowIndex i

theorem CheckingId.later (p : CheckingId s t pc i) (q : CertCursor rememberCode t u j)
    (bp : gpr u 5 = gpr t 5) (sp : gpr u 4 = gpr t 4) (a : gpr u 3 = gpr t 3)
    (b : gpr u 14 = gpr t 14) (d : gpr u 12 = gpr t 12) (e : gpr u 15 = gpr t 15) :
    CheckingId s u j i :=
  ⟨p.toFrame.later q bp sp,(congrArg (BitVec.setWidth 32) a).trans p.value,
    (congrArg (BitVec.setWidth 32) b).trans p.zero,d.trans p.base,e.trans p.idx⟩

structure RememberScanning (s t : X86.State σ) (pc i k : Nat) : Prop extends Frame s t pc Nowhere where
  value : dword t 3 = BitVec.ofNat 32 i
  zero : dword t 14 = 0
  ptr : gpr t 13 = cell i 12
  index : gpr t 12 = BitVec.ofNat 64 k
  slot : gpr t 15 = idSlot k

variable [Separate σ] [StackModel σ]

theorem scanCompare (cmp : HighStrcmp) (p : RememberScanning s t 0x466f i k)
    (h : Seen s.external seen) (hk : k < seen.length) (str : StringRow s.external i bs) :
    ∃ u, RememberScanning s u 0x4697 i k ∧ (dword u 0 = 0 ↔ bs = seen[k]) := by
  have small := str.small
  have := h.bound
  have ptr : gpr t 13 + 0 = cell i 12 := by
    rw [p.ptr,show (0 : Word) = 0#64 from rfl,BitVec.add_zero]
  obtain ⟨l,hl,field,left⟩ := (p.string str).source
  obtain ⟨a,ha,ga⟩ := x466f (CertCursor.start (p.site rememberFound))
    (p.loaded.read (ptr.symm ▸ cell_area small (by decide)))
  rw [ptr,show memLoad _ _ 32 = _ from field,u32_widen (by omega)] at ga
  obtain ⟨b,hb,gb⟩ := x4673 ha
  obtain ⟨c,hc,gc⟩ := x467a hb
  have src : gpr b 7 + gpr b 2 = bump decoded l := by rw [BitVec.add_comm,gb,ga]; rfl
  rw [src] at gc
  have pc := p.toFrame.later hc (by rw [gc,gb,ga]; rfl) (by rw [gc,gb,ga]; rfl)
  have addr : gpr c 15 + 0 = idSlot k := by
    rw [show (0 : Word) = 0#64 from rfl,BitVec.add_zero,gc,gb,ga]; exact p.slot
  obtain ⟨j,slot,other⟩ := (pc.names h).row k hk
  have small' := other.small
  obtain ⟨d,hd,gd⟩ := x467d (CertCursor.start (pc.site rememberFound))
    (pc.loaded.read (addr.symm ▸ idSlot_area (by omega)))
  rw [addr,show memLoad _ _ 32 = _ from slot,u32_widen (by omega)] at gd
  have val : gpr d 0 = BitVec.ofNat 64 j := by rw [gd]; rfl
  obtain ⟨e,he,ge⟩ := x4680 hd
  rw [val,show (0 : Word) = 0#64 from rfl,rowAddress] at ge
  obtain ⟨f,hf,gf⟩ := x4684 he
  have pf := pc.later hf (by rw [gf,ge,gd]; rfl) (by rw [gf,ge,gd]; rfl)
  have ea : gpr f 1 + (gpr f 0 <<< (2 : Nat)) + 0xc = cell j 12 := by rw [gf,ge]; rfl
  obtain ⟨g,hg,gg⟩ := x468b (CertCursor.start (pf.site rememberFound)) (pf.loaded.read (ea.symm ▸ cell_area small' (by decide)))
  obtain ⟨v,hv,loc,right⟩ := other.source
  rw [ea,hf.mem,show memLoad _ _ 32 = _ from loc,u32_widen (by omega)] at gg
  obtain ⟨r,hr,gr⟩ := x468f hg
  have src' : gpr g 6 + gpr g 2 = bump decoded v := by
    rw [BitVec.add_comm,gg,gf,ge,gd,gc,gb]; rfl
  rw [src'] at gr
  have pr := pf.later hr (by rw [gr,gg]; rfl) (by rw [gr,gg]; rfl)
  obtain ⟨y,w,edge⟩ := x4692 (pr.site rememberFound) pr.pushRoom
  obtain ⟨u,pu,eq,keep⟩ := pr.strcmp (xs := bs) (ys := seen[k]) cmp w edge
    (by rw [hr.mem,hf.mem,hc.mem,gr,gg,gf,ge,gd,gc]; exact left)
    (by rw [hr.mem,hf.mem,gr]; exact right)
  refine ⟨u,⟨pu,?_,?_,?_,?_,?_⟩,eq⟩
  · rw [dword,keep 3 (by decide),gr,gg,gf,ge,gd,gc,gb,ga]; exact p.value
  · rw [dword,keep 14 (by decide),gr,gg,gf,ge,gd,gc,gb,ga]; exact p.zero
  · rw [keep 13 (by decide),gr,gg,gf,ge,gd,gc,gb,ga]; exact p.ptr
  · rw [keep 12 (by decide),gr,gg,gf,ge,gd,gc,gb,ga]; exact p.index
  · rw [keep 15 (by decide),gr,gg,gf,ge,gd,gc,gb,ga]; exact p.slot

theorem scanNext (p : RememberScanning s t 0x469b i k) (h : Seen s.external seen) (hk : k < seen.length) :
    (if k+1 < seen.length then ∃ u, RememberScanning s u 0x466f i (k+1)
    else ∃ u, Frame s u 0x46b1 Nowhere ∧ dword u 3 = BitVec.ofNat 32 i ∧
      gpr u 0 = BitVec.ofNat 64 seen.length) := by
  have := h.bound
  obtain ⟨a,ha,ga⟩ := x469b (CertCursor.start (p.site rememberFound))
  rw [p.index,rowStep] at ga
  have pa := p.toFrame.later ha (by rw [ga]; rfl) (by rw [ga]; rfl)
  obtain ⟨b,hb,gb⟩ := x469e (CertCursor.start (pa.site rememberFound))
    (pa.loaded.read (.inr (.inr (.inl (by decide)))))
  have count : memLoad a.external 0x1008a7744 32 = _ := (pa.names h).count
  rw [count,u32_widen (by omega)] at gb
  obtain ⟨c,hc,gc⟩ := x46a4 hb
  have slot : gpr b 15 = idSlot k := by rw [gb,ga]; exact p.slot
  rw [slot,nextSlot] at gc
  obtain ⟨d,hd,gd,fd⟩ := x46a8 hc
  obtain ⟨e,he,ge⟩ := x46ab hd
  have idx : gpr c 12 = BitVec.ofNat 64 (k+1) := by rw [gc,gb,ga]; rfl
  have n : gpr c 0 = BitVec.ofNat 64 seen.length := by rw [gc,gb]; rfl
  rw [fd,idx,n,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),
    BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at he
  split
  · next lt =>
    rw [decide_eq_true lt] at he
    have pe := pa.later he (by rw [ge,gd,gc,gb]; rfl) (by rw [ge,gd,gc,gb]; rfl)
    refine ⟨e,pe,?_,?_,?_,?_,?_⟩
    · rw [dword,ge,gd,gc,gb,ga]; exact p.value
    · rw [dword,ge,gd,gc,gb,ga]; exact p.zero
    · rw [ge,gd,gc,gb,ga]; exact p.ptr
    · rw [ge,gd,idx]
    · rw [ge,gd,gc]; rfl
  · next geq =>
    rw [decide_eq_false geq] at he
    obtain ⟨u,hu,gu⟩ := x46ad he
    have pu := pa.later hu (by rw [gu,ge,gd,gc,gb]; rfl) (by rw [gu,ge,gd,gc,gb]; rfl)
    exact ⟨u,pu,by rw [dword,gu,ge,gd,gc,gb,ga]; exact p.value,by rw [gu,ge,gd,n]⟩

theorem scanLoop (cmp : HighStrcmp) {t : X86.State σ} {k : Nat} (p : RememberScanning s t 0x466f i k)
    (h : Seen s.external seen) (space : seen.length < 137)
    (hk : k < seen.length) (str : StringRow s.external i bs) :
    (if bs ∈ seen.drop k then ∃ u, RememberDone s u seen seen 0 ∧ CertWalk s u
    else ∃ u, RememberDone s u seen (seen ++ [bs]) 1 ∧ CertWalk s u) := by
  obtain ⟨a,pa,eq⟩ := scanCompare cmp p h hk str
  obtain ⟨b,hb,gb,fb⟩ := x4697 (CertCursor.start (pa.site rememberFound))
  obtain ⟨c,hc,gc⟩ := x4699 hb
  rw [fb] at hc
  have pc := pa.toFrame.later hc (by rw [gc,gb]) (by rw [gc,gb])
  have zero : dword c 14 = 0 := by rw [dword,gc,gb]; exact pa.zero
  rw [List.drop_eq_getElem_cons hk]
  by_cases hit : bs = seen[k]
  · rw [ite_eq_left (List.mem_cons.mpr (.inl hit))]
    rw [eq.mpr hit,beq_self_eq_true] at pc
    exact rememberSame pc h zero (by decide)
  rw [beq_eq_false_iff_ne.mpr (fun w => hit (eq.mp w))] at pc
  have q : RememberScanning s c 0x469b i k := ⟨pc,by rw [dword,gc,gb]; exact pa.value,zero,
    by rw [gc,gb]; exact pa.ptr,by rw [gc,gb]; exact pa.index,by rw [gc,gb]; exact pa.slot⟩
  have more := scanNext q h hk
  simp only [List.mem_cons,hit,false_or]
  split at more
  · next lt =>
    obtain ⟨u,pu⟩ := more
    exact scanLoop cmp pu h space lt str
  · next stop =>
    obtain ⟨u,pu,idx,count⟩ := more
    rw [List.drop_eq_nil_of_le (by omega),ite_eq_right (by simp)]
    exact rememberInsert pu h space str idx count
termination_by seen.length-k

theorem rememberScan (cmp : HighStrcmp) (p : CheckingId s t 0x4649 i)
    (h : Seen s.external seen) (str : StringRow s.external i bs) :
    (if seen.length < 137 ∧ bs ∉ seen then ∃ u, RememberDone s u seen (seen ++ [bs]) 1 ∧ CertWalk s u
     else ∃ u, RememberDone s u seen seen 0 ∧ CertWalk s u) := by
  have := h.bound
  obtain ⟨a,ha,ga⟩ := x4649 (CertCursor.start (p.site rememberFound))
    (p.loaded.read (.inr (.inr (.inl (by decide)))))
  have count : memLoad t.external 0x1008a7744 32 = _ := (p.names h).count
  rw [count,u32_widen (by omega)] at ga
  have val : dword a 0 = BitVec.ofNat 32 seen.length := by rw [dword,ga]; exact u32_narrow
  obtain ⟨b,hb,gb,fb⟩ := x464f ha
  obtain ⟨c,hc,gc⟩ := x4654 hb
  rw [fb,val] at hc
  have pc := p.toFrame.later hc (by rw [gc,gb,ga]; rfl) (by rw [gc,gb,ga]; rfl)
  by_cases full : seen.length = 137
  · rw [ite_eq_right (fun w => by omega)]
    rw [full] at pc
    apply rememberSame pc h _ (by decide)
    rw [dword,gc,gb,ga]; exact p.zero
  have room : seen.length < 137 := by omega
  have ne : BitVec.ofNat 32 seen.length ≠ 137 := by
    rw [Ne,← BitVec.toNat_inj,u32_nat (by omega)]; exact full
  rw [beq_eq_false_iff_ne.mpr ne] at pc
  obtain ⟨d,hd,gd,fd⟩ := x4656 (CertCursor.start (pc.site rememberFound))
  obtain ⟨e,he,ge⟩ := x4658 hd
  have n : dword c 0 = BitVec.ofNat 32 seen.length := by rw [dword,gc,gb]; exact val
  rw [fd,n] at he
  by_cases z : seen.length = 0
  · have empty := List.length_eq_zero_iff.mp z
    rw [ite_eq_left ⟨room,by simp [empty]⟩]
    rw [z] at he
    obtain ⟨u,hu,gu⟩ := x46af he
    rw [BitVec.xor_self] at gu
    have pu := pc.later hu (by rw [gu,ge,gd]; rfl) (by rw [gu,ge,gd]; rfl)
    exact rememberInsert pu h room str (by rw [dword,gu,ge,gd,gc,gb,ga]; exact p.value)
      (by rw [gu,z]; rfl)
  have pos : 0 < seen.length := by omega
  have nz : BitVec.ofNat 32 seen.length ≠ 0 := by
    rw [Ne,← BitVec.toNat_inj,u32_nat (by omega)]; exact z
  rw [beq_eq_false_iff_ne.mpr nz] at he
  obtain ⟨f,hf,gf⟩ := x465a he
  obtain ⟨g,hg,gg⟩ := x465e hf
  obtain ⟨k,hk,gk⟩ := x4662 hg
  obtain ⟨r,hr,gr⟩ := x4669 hk
  obtain ⟨u,hu,gu⟩ := x466c hr
  rw [BitVec.xor_self] at gr gu
  have pu := pc.later hu (by rw [gu,gr,gk,gg,gf,ge,gd]; rfl) (by rw [gu,gr,gk,gg,gf,ge,gd]; rfl)
  have scan : RememberScanning s u 0x466f i 0 := by
    refine ⟨pu,?_,?_,?_,?_,?_⟩
    · rw [dword,gu,gr,gk,gg,gf,ge,gd,gc,gb,ga]; exact p.value
    · rw [dword,gu,gr]; rfl
    · have base : gpr e 12 = values := by rw [ge,gd,gc,gb,ga]; exact p.base
      have idx : gpr e 15 = rowIndex i := by rw [ge,gd,gc,gb,ga]; exact p.idx
      rw [gu,gr,gk,gg,gf,base,idx]
      change values + _ + (0 : Word) + 12 = _
      rw [show (0 : Word) = 0#64 from rfl,BitVec.add_zero]; rfl
    · rw [gu]; rfl
    · rw [gu,gr,gk]; rfl
  have loop := scanLoop cmp scan h room pos str
  rw [List.drop_zero] at loop
  split at loop
  · next hit => rw [ite_eq_right (fun w => w.2 hit)]; exact loop
  · next fresh => rw [ite_eq_left ⟨room,fresh⟩]; exact loop

theorem checkId (cmp : HighStrcmp) (p : CheckingId s t 0x461f i)
    (h : Seen s.external seen) (str : StringRow s.external i bs) :
    (if bs ≠ [] ∧ bs.length ≤ 1048576 ∧ seen.length < 137 ∧ bs ∉ seen then
      ∃ u, RememberDone s u seen (seen ++ [bs]) 1 ∧ CertWalk s u
     else ∃ u, RememberDone s u seen seen 0 ∧ CertWalk s u) := by
  have ea : gpr t 12 + (gpr t 15 <<< (2 : Nat)) + 12 = cell i 12 := by rw [p.base,p.idx]; rfl
  obtain ⟨l,hl,field,text⟩ := (p.string str).source
  obtain ⟨a,ha,ga⟩ := x461f (CertCursor.start (p.site rememberFound)) (p.loaded.read (ea.symm ▸ cell_area str.small (by decide)))
  rw [ea,show memLoad _ _ 32 = _ from field,u32_widen (by omega)] at ga
  obtain ⟨b,hb,gb⟩ := x4624 ha
  have addr : gpr b 7 + gpr b 0 = bump decoded l := by rw [BitVec.add_comm,gb,ga]; rfl
  have loc : gpr b 7 + (gpr b 0 <<< (0 : Nat)) + 0 = bump decoded l := by
    rw [BitVec.shiftLeft_zero,show (0 : Word) = 0#64 from rfl,BitVec.add_zero,addr]
  have pb := p.later hb (by rw [gb,ga]; rfl) (by rw [gb,ga]; rfl)
    (by rw [gb,ga]; rfl) (by rw [gb,ga]; rfl) (by rw [gb,ga]; rfl) (by rw [gb,ga]; rfl)
  have := text.lo
  have := text.hi
  obtain ⟨c,hc,gc,fc⟩ := x462b (CertCursor.start (pb.site rememberFound))
    (by rw [loc]; exact pb.loaded.read (.inr (.inr (.inl (by omega)))))
  obtain ⟨d,hd,gd⟩ := x462f hc
  rw [fc,loc,hb.mem] at hd
  by_cases empty : bs = []
  · rw [ite_eq_right (fun h => h.1 empty)]
    rw [text.first.mpr empty,beq_self_eq_true] at hd
    exact rememberSame (pb.toFrame.later hd (by rw [gd,gc]) (by rw [gd,gc])) h
      (by rw [dword,gd,gc]; exact pb.zero) (by decide)
  rw [beq_eq_false_iff_ne.mpr (fun hz => empty (text.first.mp hz))] at hd
  obtain ⟨e,he,ge⟩ := x4635 hd
  have src : gpr d 7 + gpr d 0 = bump decoded l := by rw [gd,gc,addr]
  rw [src] at ge
  have pe := pb.later he (by rw [ge,gd,gc]; rfl) (by rw [ge,gd,gc]; rfl)
    (by rw [ge,gd,gc]; rfl) (by rw [ge,gd,gc]; rfl) (by rw [ge,gd,gc]; rfl) (by rw [ge,gd,gc]; rfl)
  obtain ⟨f,w,edge⟩ := x4638 (pe.site rememberFound) pe.pushRoom
  obtain ⟨g,pg,len,keep⟩ := pe.toFrame.strlen (bs := bs) w edge
    (by rw [he.mem,hb.mem,ge]; exact text)
  have after : CheckingId s g 0x463d i :=
    ⟨pg,by rw [dword,keep 3 (by decide)]; exact pe.value,
      by rw [dword,keep 14 (by decide)]; exact pe.zero,
      (keep 12 (by decide)).trans pe.base,(keep 15 (by decide)).trans pe.idx⟩
  obtain ⟨r,hr,gr,fr⟩ := x463d (CertCursor.start (pg.site rememberFound))
  obtain ⟨u,hu,gu⟩ := x4643 hr
  rw [fr,len,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by have := str.bound; omega),
    show (0x100000 : Word).toNat = 1048576 from rfl] at hu
  have pu := after.later hu (by rw [gu,gr]) (by rw [gu,gr]) (by rw [gu,gr])
    (by rw [gu,gr]) (by rw [gu,gr]) (by rw [gu,gr])
  by_cases fit : bs.length ≤ 1048576
  · rw [decide_eq_true fit] at pu
    simpa only [ne_eq,empty,not_false_eq_true,fit,true_and] using rememberScan cmp pu h str
  · rw [decide_eq_false fit] at pu
    rw [ite_eq_right (fun h => fit h.2.1)]
    exact rememberSame pu.toFrame h pu.zero (by decide)

theorem rememberKind (cmp : HighStrcmp) (p : CheckingId s t 0x4614 i)
    (h : Seen s.external seen) (small : i ≤ 65536) (str : MaybeString s.external i opt) :
    (match opt with
     | none => ∃ u, RememberDone s u seen seen 0 ∧ CertWalk s u
     | some bs =>
       if bs ≠ [] ∧ bs.length ≤ 1048576 ∧ seen.length < 137 ∧ bs ∉ seen then
         ∃ u, RememberDone s u seen (seen ++ [bs]) 1 ∧ CertWalk s u
       else ∃ u, RememberDone s u seen seen 0 ∧ CertWalk s u) := by
  have ea : gpr t 12 + (gpr t 15 <<< (2 : Nat)) + 0 = cell i 0 := by rw [p.base,p.idx]; rfl
  obtain ⟨a,ha,ga,fa⟩ := x4614 (CertCursor.start (p.site rememberFound)) (p.loaded.read (ea.symm ▸ cell_area small (by decide)))
  obtain ⟨b,hb,gb⟩ := x4619 ha
  have := cell_nat small (k := 0) (by decide)
  have := p.args.room.1
  have same := p.total.load (cell i 0) 32 (by omega) (by simp only [Spills,Nowhere,or_false]; intros; omega)
  rw [fa,ea,same] at hb
  have pb := p.later hb (by rw [gb,ga]) (by rw [gb,ga]) (by rw [gb,ga])
    (by rw [gb,ga]) (by rw [gb,ga]) (by rw [gb,ga])
  cases str with
  | other ne =>
    rw [beq_eq_false_iff_ne.mpr ne] at pb
    exact rememberSame pb.toFrame h pb.zero (by decide)
  | string kind text =>
    rw [show memLoad _ _ 32 = 3 from kind,beq_self_eq_true] at pb
    exact checkId cmp pb h text

theorem remember_run (cmp : HighStrcmp) (site : Binary.Site rememberCode s 0x45e6)
    (args : CalleeArgs s) (h : Seen s.external seen)
    (arg : dword s 7 = BitVec.ofNat 32 i) (small : i ≤ 65536)
    (lookup : i ≠ 0 → MaybeString s.external i opt) (safe : SafeReturn (stackTop s)) :
    (if i = 0 then ∃ u, RememberDone s u seen seen 1 ∧ CertWalk s u else
     match opt with
     | none => ∃ u, RememberDone s u seen seen 0 ∧ CertWalk s u
     | some bs =>
       if bs ≠ [] ∧ bs.length ≤ 1048576 ∧ seen.length < 137 ∧ bs ∉ seen then
         ∃ u, RememberDone s u seen (seen ++ [bs]) 1 ∧ CertWalk s u
       else ∃ u, RememberDone s u seen seen 0 ∧ CertWalk s u) := by
  obtain ⟨a,pa,bp⟩ := rememberSave (savedLayout args.room args.loaded args.target rememberFound) site
  have cur : Loaded a.external := pa.mem.symm ▸ (changeSaved args.room 6 (by decide)).live args.loaded
  have ptr : pushAddr a = slotSP s 7 := by rw [pushAddr,pa.sp]; rfl
  have atPtr : (pushAddr a).toNat = (stackPtr s).toNat - 56 := by
    rw [ptr,args.room.sp 7 (by decide)]
  obtain ⟨lo,hi⟩ := args.room
  obtain ⟨b,w,edge⟩ := x45f3 pa.toSite (cur.write (.inr (.inl (by omega))))
  have pb : Frame s b 0x45f4 Nowhere :=
    ⟨Callee.enter args pa.toSaving bp w,safe,pa.cert.join (.one edge)⟩
  obtain ⟨c,hc,gc⟩ := x45f4 (CertCursor.start (pb.site rememberFound))
  obtain ⟨d,hd,gd,fd⟩ := x45fa hc
  obtain ⟨e,he,ge⟩ := x45fc hd
  have val : dword c 7 = BitVec.ofNat 32 i := by
    have eq : gpr c 7 = gpr s 7 := by
      rw [gc]; exact (w.keep 7 (by decide)).trans (pa.keep 7 (by decide) (by decide))
    rw [dword,eq]; exact arg
  rw [fd,val] at he
  have pe := pb.later he (by rw [ge,gd,gc]; rfl) (by rw [ge,gd,gc]; rfl)
  split
  · next empty =>
    rw [empty] at pe
    exact rememberSame pe h (by rw [dword,ge,gd,gc]; rfl) (by decide)
  · next nz =>
    have ne : BitVec.ofNat 32 i ≠ 0 := by
      rw [Ne,← BitVec.toNat_inj,u32_nat (by omega)]; exact nz
    rw [beq_eq_false_iff_ne.mpr ne] at pe
    obtain ⟨f,hf,gf⟩ := x4602 (CertCursor.start (pe.site rememberFound))
    have arg1 : dword e 7 = BitVec.ofNat 32 i := by rw [dword,ge,gd]; exact val
    rw [arg1,u32_widen (by omega)] at gf
    obtain ⟨g,hg,gg⟩ := x4604 hf
    have arg2 : dword f 7 = BitVec.ofNat 32 i := by rw [dword,gf]; exact arg1
    rw [arg2,u32_widen (by omega)] at gg
    obtain ⟨k,hk,gk⟩ := x4606 hg
    have idx : gpr g 0 = BitVec.ofNat 64 i := by rw [gg]; rfl
    rw [idx,show (0 : Word) = 0#64 from rfl,rowAddress] at gk
    obtain ⟨r,hr,gr⟩ := x460a hk
    obtain ⟨u,hu,gu⟩ := x4611 hr
    rw [BitVec.xor_self] at gu
    have pu := pe.later hu (by rw [gu,gr,gk,gg,gf]; rfl) (by rw [gu,gr,gk,gg,gf]; rfl)
    have check : CheckingId s u 0x4614 i :=
      ⟨pu,by rw [dword,gu,gr,gk,gg,gf]; exact u32_narrow,by rw [dword,gu]; rfl,
        by rw [gu,gr]; rfl,by rw [gu,gr,gk]; rfl⟩
    cases opt <;> exact rememberKind cmp check h small (lookup nz)

end Checked.Remember

theorem highRememberOfStrcmp (cmp : HighStrcmp) : HighRemember := by
  intro σ _ _ _ _ _ _ _ _ s i seen opt site args names arg small lookup safe
  cases opt <;> exact Checked.Remember.remember_run cmp site args names arg small lookup safe

end JobChannel.HTTPS.Agent.ServiceElf.Decode
