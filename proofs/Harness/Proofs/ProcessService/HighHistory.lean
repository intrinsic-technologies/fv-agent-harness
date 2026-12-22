import Harness.Proofs.ProcessService.HighHistoryGuard
import Harness.Proofs.ProcessTransportCursorMemcpy

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000
namespace JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked.History
open scoped JobChannel.HTTPS.Agent.ServiceElf.Transport.DecoderScope
open Transport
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

structure Row (s t : X86.State σ) (pc : Nat) (bs : Bytes) (a i : Nat) : Prop
    extends Along s t pc bs where
  initial : dword t 12 = BitVec.ofNat 32 (a+1)
  base : gpr t 13 = values
  index : dword t 0 = BitVec.ofNat 32 i

def LoopHead (s : X86.State σ) (bs : Bytes) (a i stop : Nat) :=
  if i < stop then ∃ t, Row s t 0x403d bs a i else ∃ t, Along s t 0x4089 bs

variable [Separate σ]

theorem historyIndex (p : Along s t 0x401e []) (data : Retained s.external raw a stop chunks) :
    LoopHead s [] a (a+1) stop := by
  have := data.lower
  have := data.upper
  have small : a ≤ 65536 := by omega
  obtain ⟨b,hb,gb⟩ := x401e (CertCursor.start p.toSite) (p.loaded.read stored_area.2.1)
  have root : memLoad t.external 0x100de7770 32 = _ := p.field (by decide) data.root
  rw [root,u32_widen (by omega)] at gb
  have val : gpr b 0 = BitVec.ofNat 64 a := by rw [gb]; rfl
  obtain ⟨c,hc,gc⟩ := x4024 hb
  rw [val,show BitVec.ofNat 64 a + 0x1 = BitVec.ofNat 64 (a+1) from
    (BitVec.ofNat_add a 1).symm,u32_narrow,u32_widen (by omega)] at gc
  have keep : gpr c 0 = BitVec.ofNat 64 a := by rw [gc]; exact val
  obtain ⟨d,hd,gd⟩ := x4028 hc
  rw [keep,show (0 : Word) = 0#64 from rfl,rowAddress] at gd
  obtain ⟨e,he,ge⟩ := x402c hd
  have pe := p.later he (by rw [ge,gd,gc,gb]; rfl) (by rw [ge,gd,gc,gb]; rfl)
  have init : dword e 12 = BitVec.ofNat 32 (a+1) := by
    rw [dword,ge,gd,gc]
    exact u32_narrow
  have addr : gpr e 13 + (gpr e 0 <<< (2 : Nat)) + 4 = cell a 4 := by rw [ge,gd]; rfl
  obtain ⟨f,hf,gf,ff⟩ := x4033 (CertCursor.start pe.toSite) (pe.loaded.read (addr.symm ▸ cell_area small (by decide)))
  obtain ⟨g,hg,gg⟩ := x4038 hf
  rw [ff,init,addr,pe.cell small (by decide) data.table,u32_nat (by omega),u32_nat (by omega)] at hg
  unfold LoopHead
  split
  · next lt =>
    rw [decide_eq_true lt] at hg
    obtain ⟨v,hv,gv⟩ := x403a hg
    have before : dword g 12 = BitVec.ofNat 32 (a+1) := by rw [dword,gg,gf]; exact init
    rw [before,u32_widen (by omega)] at gv
    refine ⟨v,pe.later hv (by rw [gv,gg,gf]; rfl) (by rw [gv,gg,gf]; rfl),?_,?_,?_⟩
    · rw [dword,gv]; exact before
    · rw [gv,gg,gf,ge]; rfl
    · rw [dword,gv]; exact u32_narrow
  · next geq =>
    rw [decide_eq_false geq] at hg
    exact ⟨g,pe.later hg (by rw [gg,gf]) (by rw [gg,gf])⟩

theorem historyNext (p : Along s t 0x4073 bs)
    (data : Retained s.external raw a stop chunks) (small : i ≤ 65536)
    (init : dword t 12 = BitVec.ofNat 32 (a+1))
    (base : gpr t 13 = values) (idx : gpr t 14 = rowIndex i)
    (next : field32 s.external (cell i 4) j) (lim : j ≤ stop) :
    LoopHead s bs a j stop := by
  have := data.lower
  have := data.upper
  have rootSmall : a ≤ 65536 := by omega
  have addr : gpr t 13 + (gpr t 14 <<< (2 : Nat)) + 4 = cell i 4 := by rw [base,idx]; rfl
  obtain ⟨b,hb,gb⟩ := x4073 (CertCursor.start p.toSite) (p.loaded.read (addr.symm ▸ cell_area small (by decide)))
  rw [addr,p.cell small (by decide) next,u32_widen (by omega)] at gb
  have pb := p.later hb (by rw [gb]; rfl) (by rw [gb]; rfl)
  obtain ⟨c,hc,gc⟩ := x4078 (CertCursor.start pb.toSite) (pb.loaded.read stored_area.2.1)
  have root : memLoad b.external 0x100de7770 32 = _ := pb.field (by decide) data.root
  rw [root,u32_widen (by omega)] at gc
  have val : gpr c 1 = BitVec.ofNat 64 a := by rw [gc]; rfl
  obtain ⟨d,hd,gd⟩ := x407e hc
  rw [val,show (0 : Word) = 0#64 from rfl,rowAddress] at gd
  have pd := pb.later hd (by rw [gd,gc]; rfl) (by rw [gd,gc]; rfl)
  have ea : gpr d 13 + (gpr d 1 <<< (2 : Nat)) + 4 = cell a 4 := by
    have ag : gpr d 13 = values := by rw [gd,gc,gb]; exact base
    rw [ag,gd]; rfl
  have num : dword d 0 = BitVec.ofNat 32 j := by rw [dword,gd,gc,gb]; exact u32_narrow
  obtain ⟨e,he,ge,fe⟩ := x4082 (CertCursor.start pd.toSite) (pd.loaded.read (ea.symm ▸ cell_area rootSmall (by decide)))
  obtain ⟨f,hf,gf⟩ := x4087 he
  rw [fe,num,ea,pd.cell rootSmall (by decide) data.table,u32_nat (by omega),u32_nat (by omega)] at hf
  unfold LoopHead
  split
  · next lt =>
    rw [decide_eq_true lt] at hf
    refine ⟨f,pd.later hf (by rw [gf,ge]) (by rw [gf,ge]),?_,?_,?_⟩
    · rw [dword,gf,ge,gd,gc,gb]; exact init
    · rw [gf,ge,gd,gc,gb]; exact base
    · rw [dword,gf,ge]; exact num
  · next geq =>
    rw [decide_eq_false geq] at hf
    exact ⟨f,pd.later hf (by rw [gf,ge]) (by rw [gf,ge])⟩

omit [Separate σ] in
theorem Along.emit (p : Along s t i bs) (site : Binary.Site historyCode u j)
    (path : CertWalk t u) (sp : stackPtr u = stackPtr t) (dst : gpr u 3 = bump (gpr t 3) xs.length)
    (ch : Changed t.external u.external (fun k => LocalWrites s 0 k ∨ SpanAt (gpr t 3) xs.length k))
    (out : Resident u.external (gpr t 3) xs) (fit : bs.length + xs.length ≤ (dword s 1).toNat) :
    Along s u j (bs ++ xs) :=
  ⟨p.toAtHistory.emit site path.forget sp dst ch out fit,p.cert.join path,p.safe⟩

theorem historyComma (r : Row s t 0x4042 bs a i) (fit : bs.length+1 ≤ (dword s 1).toNat) :
    ∃ u, Row s u 0x4048 (bs ++ [44]) a i := by
  have := r.dest
  have := r.args.high
  have := r.args.low
  have area : Area (gpr t 3) 1 := .inr (.inr (.inr (.inr (by omega))))
  obtain ⟨b,w,step⟩ := x4042 r.toSite (by rw [show (0 : Word) = 0#64 from rfl,BitVec.add_zero]; exact r.loaded.write area)
  rw [show (0 : Word) = 0#64 from rfl,BitVec.add_zero] at w
  have ch : Changed t.external b.external (SpanAt (gpr t 3) 1) := by
    rw [w.mem]
    exact change _ _ _ (by omega)
  have site : Binary.Site historyCode b 0x4045 :=
    ⟨w.ready,w.rip,r.wide,(ch.live r.loaded).code historyFound⟩
  obtain ⟨c,hc,gc⟩ := x4045 (CertCursor.start site)
  have out : Resident b.external (gpr t 3) [44] := by
    rw [w.mem]
    exact r.loaded.put (a := t) _ 44 area
  refine ⟨c,r.toAlong.emit hc.toSite (.cons step hc.cert) ?_ ?_ ?_ ?_ fit,?_,?_,?_⟩
  · change gpr c 4 = _
    rw [gc,w.regs]; rfl
  · rw [gc,w.regs]; rfl
  · rw [hc.mem]; exact ch.widen (fun _ h => .inr h)
  · rw [hc.mem]; exact out
  · rw [dword,gc,w.regs]; exact r.initial
  · rw [gc,w.regs]; exact r.base
  · rw [dword,gc,w.regs]; exact r.index

theorem historySeparator {first : Bool} (r : Row s t 0x403d bs a i) (small : i ≤ 65536)
    (ord : if first then i = a+1 else a+1 < i)
    (fit : bs.length + (if first then 0 else 1) ≤ (dword s 1).toNat) :
    ∃ u, Row s u 0x4048 (bs ++ (if first then [] else [44])) a i := by
  obtain ⟨b,hb,gb,fb⟩ := x403d (CertCursor.start r.toSite)
  obtain ⟨c,hc,gc⟩ := x4040 hb
  rw [fb,r.index,r.initial] at hc
  have now : Row s c _ bs a i :=
    ⟨r.toAlong.later hc (by rw [gc,gb]) (by rw [gc,gb]),
      by rw [dword,gc,gb]; exact r.initial,by rw [gc,gb]; exact r.base,
      by rw [dword,gc,gb]; exact r.index⟩
  cases first with
  | true =>
    change i = a+1 at ord
    rw [ord,beq_self_eq_true] at now
    simp only [ord,ite_true,List.append_nil]
    exact ⟨c,now⟩
  | false =>
    change a+1 < i at ord
    have ne : BitVec.ofNat 32 i ≠ BitVec.ofNat 32 (a+1) := by
      rw [Ne,← BitVec.toNat_inj,u32_nat (by omega),u32_nat (by omega)]
      omega
    rw [beq_eq_false_iff_ne.mpr ne] at now
    exact historyComma now fit

variable {l r : Nat}

structure CopyRow (s t : X86.State σ) (bs : Bytes) (a i l n : Nat) : Prop
    extends Along s t 0x406b bs where
  initial : dword t 12 = BitVec.ofNat 32 (a+1)
  base : gpr t 13 = values
  index : gpr t 14 = rowIndex i
  sizeReg : gpr t 15 = BitVec.ofNat 64 n
  dst : gpr t 7 = gpr t 3
  src : gpr t 6 = bump decoded l
  count : gpr t 2 = BitVec.ofNat 64 n

theorem historyOffsets (p : Row s t 0x4048 bs a i) (small : i ≤ 65536)
    (start : field32 s.external (cell i 12) l) (finish : field32 s.external (cell i 16) r)
    (order : l < r) (bound : r ≤ 4194304) :
    ∃ u, CopyRow s u bs a i l (r-l) := by
  obtain ⟨b,hb,gb⟩ := x4048 (CertCursor.start p.toSite)
  rw [p.index,u32_widen (by omega)] at gb
  have val : gpr b 0 = BitVec.ofNat 64 i := by rw [gb]; rfl
  obtain ⟨c,hc,gc⟩ := x404a hb
  rw [val,show (0 : Word) = 0#64 from rfl,rowAddress] at gc
  have pc := p.toAlong.later hc (by rw [gc,gb]; rfl) (by rw [gc,gb]; rfl)
  have addr : gpr c 13 + (gpr c 14 <<< (2 : Nat)) + 0xc = cell i 12 := by
    have base : gpr c 13 = values := by rw [gc,gb]; exact p.base
    rw [base,gc]; rfl
  obtain ⟨d,hd,gd⟩ := x404e (CertCursor.start pc.toSite) (pc.loaded.read (addr.symm ▸ cell_area small (by decide)))
  rw [addr,pc.cell small (by decide) start,u32_widen (by omega)] at gd
  have pd := pc.later hd (by rw [gd]; rfl) (by rw [gd]; rfl)
  have ea : gpr d 13 + (gpr d 14 <<< (2 : Nat)) + 0x10 = cell i 16 := by
    have base : gpr d 13 = values := by rw [gd,gc,gb]; exact p.base
    rw [base,gd,gc]; rfl
  obtain ⟨e,he,ge⟩ := x4053 (CertCursor.start pd.toSite) (pd.loaded.read (ea.symm ▸ cell_area small (by decide)))
  rw [ea,pd.cell small (by decide) finish,u32_widen (by omega)] at ge
  have left : dword e 6 = BitVec.ofNat 32 l := by rw [dword,ge,gd]; exact u32_narrow
  have right : dword e 15 = BitVec.ofNat 32 r := by rw [dword,ge]; exact u32_narrow
  obtain ⟨f,hf,gf⟩ := x4058 he
  rw [left,right,BitVec.ofNat_sub_ofNat_of_le _ _ (by omega) (by omega),u32_widen (by omega)] at gf
  obtain ⟨g,hg,gg⟩ := x405b hf
  have src : gpr g 6 = BitVec.ofNat 64 l := by rw [gg,gf,ge,gd]; rfl
  have val0 : gpr g 0 = decoded := by rw [gg]; rfl
  obtain ⟨h,hh,gh⟩ := x4062 hg
  rw [src,val0,BitVec.add_comm] at gh
  obtain ⟨k,hk,gk⟩ := x4065 hh
  obtain ⟨u,hu,gu⟩ := x4068 hk
  refine ⟨u,pd.later hu (by rw [gu,gk,gh,gg,gf,ge]; rfl) (by rw [gu,gk,gh,gg,gf,ge]; rfl),
    ?_,?_,?_,?_,?_,?_,?_⟩
  · rw [dword,gu,gk,gh,gg,gf,ge,gd,gc,gb]; exact p.initial
  · rw [gu,gk,gh,gg,gf,ge,gd,gc,gb]; exact p.base
  · rw [gu,gk,gh,gg,gf,ge,gd,gc]; rfl
  · rw [gu,gk,gh,gg,gf]; rfl
  · rw [gu,gk]; rfl
  · rw [gu,gk,gh]; rfl
  · rw [gu,gk,gh,gg,gf]; rfl

theorem historyCopy [StackModel σ] (p : CopyRow s t bs a i l xs.length)
    (src : Resident s.external (bump decoded l) xs)
    (bound : l + xs.length ≤ 4194304)
    (fit : bs.length + xs.length ≤ (dword s 1).toNat) :
    ∃ u, Along s u 0x4073 (bs ++ xs) ∧ dword u 12 = BitVec.ofNat 32 (a+1) ∧
      gpr u 13 = values ∧ gpr u 14 = rowIndex i := by
  obtain ⟨b,w,step⟩ := x406b p.toSite p.pushRoom
  have c := p.toAtHistory.called w
  have dst : gpr b 7 = gpr t 3 := (w.keep 7 (by decide)).trans p.dst
  have off : gpr b 6 = bump decoded l := (w.keep 6 (by decide)).trans p.src
  have size : gpr b 2 = BitVec.ofNat 64 xs.length := (w.keep 2 (by decide)).trans p.count
  have := p.dest
  have := p.args.high
  have := p.args.low
  have := c.room.1
  have base : decoded.toNat = 0x1009e7770 := rfl
  have atSrc : (gpr b 6).toNat = 0x1009e7770 + l := by rw [off,bump_nat _ _ (by omega),base]
  have atDst := congrArg BitVec.toNat dst
  have dest : Dest b xs.length := ⟨.inr (.inr (.inr (.inr (by omega)))),by omega,.inl (by omega)⟩
  have source : Resident (libSpill b) (gpr b 6) xs := by
    rw [off] at atSrc ⊢
    exact c.source p.toAtHistory src (by omega) (by omega)
  have input := copyInput c.room c.loaded dest source (.inr (.inr (.inl (by omega)))) (.inr (by omega))
  have layout := writeLayout c.room c.loaded
    (by rw [c.target]; exact Nat.lt_of_lt_of_le (by decide) p.wide) Ulib.memcpyFound dest
  obtain ⟨d,ret,cert⟩ := certMemcpyRet ⟨w.ready,w.rip,p.wide,c.loaded.code Ulib.memcpyFound⟩
    layout input size (by omega) (by rw [c.target]; decide)
  have ch : Changed t.external d.external (fun k => LocalWrites s 0 k ∨ SpanAt (gpr t 3) xs.length k) := by
    rw [ret.mem,← dst]
    exact (c.delta.widen (fun _ h => .inl h)).trans
      ((prefixChange dest _ (Nat.le_refl _)).widen (fun _ h => .inr h))
  have site : Binary.Site historyCode d 0x4070 :=
    ⟨ret.ready,ret.rip.trans c.target,p.wide,(ch.live p.loaded).code historyFound⟩
  obtain ⟨e,he,ge⟩ := x4070 (CertCursor.start site)
  have old : gpr d 3 = gpr t 3 := (ret.saved 3 (by decide)).trans (w.keep 3 (by decide))
  have delta : gpr d 15 = BitVec.ofNat 64 xs.length :=
    (ret.saved 15 (by decide)).trans ((w.keep 15 (by decide)).trans p.sizeReg)
  rw [old,delta] at ge
  have scopedCopy := DecoderScope.ofLow ret.path cert
  refine ⟨e,p.toAlong.emit he.toSite (.cons step (scopedCopy.join he.cert))
    ?_ ?_ (he.mem.symm ▸ ch) ?_ fit,?_,?_,?_⟩
  · change gpr e 4 = _
    rw [ge]; exact ret.sp.trans c.stack
  · rw [ge]; rfl
  · rw [he.mem,ret.mem,← dst]; exact fullBytes c.room c.loaded dest
  · have eq : gpr e 12 = gpr d 12 := by rw [ge]; rfl
    rw [dword,eq,ret.saved 12 (by decide),w.keep 12 (by decide)]; exact p.initial
  · rw [ge]; exact (ret.saved 13 (by decide)).trans ((w.keep 13 (by decide)).trans p.base)
  · rw [ge]; exact (ret.saved 14 (by decide)).trans ((w.keep 14 (by decide)).trans p.index)

variable [StackModel σ] {lo : Nat} {first : Bool} {parts : List Bytes}

theorem historyLoop (data : Retained s.external raw a stop chunks)
    (chain : Chain s.external raw stop i first lo parts)
    (atRow : LoopHead s bs a i stop)
    (index : if first then i = a+1 else a+1 < i)
    (fit : bs.length + (fragment first parts).length ≤ (dword s 1).toNat) :
    ∃ u, Along s u 0x4089 (bs ++ fragment first parts) := by
  induction chain generalizing bs with
  | nil =>
    simpa only [LoopHead,Nat.lt_irrefl,ite_false,fragment,List.append_nil] using atRow
  | @cons i first low l r j xs advance limit space length inside next start finish rest ih =>
    have := data.upper
    have := data.bound
    have small : i ≤ 65536 := by omega
    have len : ((raw.drop l).take (r-l)).length = r-l := by
      rw [List.length_take,List.length_drop]; omega
    rw [fragment,List.length_append,List.length_append,len] at fit
    have sep : (if first then ([] : Bytes) else [44]).length = if first then 0 else 1 := by
      cases first <;> rfl
    rw [sep] at fit
    rw [LoopHead,ite_eq_left (by omega)] at atRow
    obtain ⟨t,p⟩ := atRow
    obtain ⟨u,q⟩ := historySeparator p small index (by omega)
    obtain ⟨v,w⟩ := historyOffsets q small start finish length (by omega)
    rw [← len] at w
    obtain ⟨z,h,init,base,idx⟩ := historyCopy w (data.slice length inside) (by omega)
      (by rw [List.length_append,sep]; omega)
    have later := historyNext h data small init base idx next limit
    have after : a+1 < j := by split at index <;> omega
    have endState := ih later after (by rw [List.length_append,List.length_append,sep]; omega)
    simpa only [fragment,List.append_assoc] using endState

theorem historyReturn (p : Along s t 0x4089 (fragment true chunks))
    (data : Retained s.external raw a stop chunks) :
    ∃ u, HistoryDone s u (fragment true chunks) ∧ CertWalk s u := by
  obtain ⟨u,h,g⟩ := x4089 (CertCursor.start p.toSite) (p.loaded.read stored_area.2.2)
  have size : memLoad t.external 0x100de7774 32 = _ := p.field (by decide) data.size
  rw [size] at g
  apply (p.later h (by rw [g]; rfl) (by rw [g]; rfl)).finish
  rw [dword,g]
  change ((BitVec.ofNat 32 (fragment true chunks).length).setWidth 64).setWidth 32 = _
  rw [BitVec.setWidth_setWidth_of_le _ (by decide),BitVec.setWidth_eq]

theorem direct_history (h : Binary.Site historyCode s 0x3fbe) (args : HistoryArgs s)
    (data : Retained s.external raw a stop chunks)
    (input : Resident s.external (gpr s 7) buf)
    (len : buf.length = (dword s 6).toNat) (safe : SafeReturn (stackTop s)) :
    ∃ t, HistoryDone s t (historyResult raw buf chunks (dword s 1).toNat) ∧ CertWalk s t := by
  have guard := historyGuard h args data safe
  unfold historyResult
  split at guard
  · next valid =>
    obtain ⟨u,p,left,right,count,zero⟩ := guard
    have cmp := historyCompare p data input (valid.1.trans len.symm) left right count zero
    split at cmp
    · next same =>
      rw [ite_eq_left ⟨same,valid.2⟩]
      obtain ⟨v,q⟩ := cmp
      have beginLoop := historyIndex q data
      obtain ⟨t,r⟩ := historyLoop data data.entries beginLoop rfl (by
        rw [List.length_nil,Nat.zero_add]; exact valid.2)
      exact historyReturn r data
    · next diff =>
      rw [ite_eq_right (fun h => diff h.1)]
      exact cmp
  · next invalid =>
    rw [ite_eq_right (fun h => invalid ⟨(congrArg List.length h.1).trans len,h.2⟩)]
    exact guard

end JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked.History

namespace JobChannel.HTTPS.Agent.ServiceElf.Decode
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

theorem highHistory : HighHistory := by
  intro s raw pair data ok site args input len target
  obtain ⟨answer,a,stop,chunks,_,_,frag,_,retained⟩ := data ok
  obtain ⟨t,done,cert⟩ :=
    Checked.History.direct_history site args retained input len (by rw [target]; decide)
  refine ⟨t,?_,Transport.DecoderScope.forget cert⟩
  rw [frag]
  simpa only [historyResult,true_and] using done

end JobChannel.HTTPS.Agent.ServiceElf.Decode
