import Harness.Proofs.HighStrcmpSpec
import Harness.Proofs.ProcessService.HighRememberOps
import Harness.Proofs.ServiceDecodeRememberInsert
import Harness.Proofs.ServiceObservableLibLength

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000

namespace JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked.Remember
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open _root_.JobChannel.Harness
open ToolsArgs (slotSP libSpill)
open Transport

variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
  {s t u v : X86.State σ} {i j k n : Nat} {x : Word} {bs xs ys : Bytes}
  {seen : List Bytes} {P Q : Nat → Prop} {c : Region}

structure Frame (s t : X86.State σ) (i : Nat) (P : Nat → Prop) : Prop
    extends Callee s t i P where
  safe : SafeReturn (stackTop s)
  cert : CertWalk s t

theorem Frame.later (p : Frame s t i P) (q : CertCursor c t u j)
    (bp : gpr u 5 = gpr t 5) (sp : gpr u 4 = gpr t 4) :
    Frame s u j P :=
  ⟨p.toCallee.later q.toCursor bp sp,p.safe,p.cert.join q.cert⟩

theorem Frame.widen (p : Frame s t i P) (inc : ∀ j, P j → Q j) : Frame s t i Q :=
  ⟨p.toCallee.widen inc,p.safe,p.cert⟩

variable [Separate σ]

theorem Frame.store (p : Frame s t i P) {value : BitVec 32}
    (w : Binary.PutBlock t u j x value) (edge : CertStep t u) (area : Area x 4)
    (fit : ∀ k, SpanAt x 4 k → LocalSpan s P k) :
    Frame s u j P ∧ Changed t.external u.external (SpanAt x 4) ∧ memLoad u.external x 32 = value := by
  obtain ⟨q,d,e⟩ := p.toCallee.store w area fit (by decide) (by decide)
  exact ⟨⟨q,p.safe,p.cert.join (.one edge)⟩,d,e⟩

theorem Frame.library (p : Frame s t i P) (w : Pushed t u k (pcAt j)) (edge : CertStep t u)
    (found : c.found image) (target : (pcAt j).toNat < memoryLimit σ) (safe : SafeReturn (pcAt j)) :
    Binary.Site c u k ∧ ToolsArgs.LibLayout c u ∧ SafeReturn (stackTop u) ∧
    (∀ {a : X86.State σ} {r : Reg} {text : Bytes}, a.external = libSpill u →
      r ≠ 4 → CText t.external (gpr t r) text → ToolsArgs.CStringAt a (gpr u r) text) ∧
    (∀ {v : X86.State σ} {z : Word}, ToolsArgs.Returned c u v (libSpill u) z → CertWalk u v →
      Frame s v j P ∧ ∀ r ∈ preserved, gpr v r = gpr t r) := by
  obtain ⟨low,high⟩ := p.args.room
  have := p.spNat
  have eq : (pushAddr t).toNat = (stackPtr t).toNat-8 := sub_nat (by change 8 ≤ _; omega)
  have := congrArg BitVec.toNat w.sp
  have room : Room u := by unfold Room; omega
  have init : Changed t.external u.external (SpanAt (pushAddr t) 8) := by
    rw [w.mem]; exact change _ _ _ (by omega)
  have ok := init.live p.loaded
  have := room.push
  have d : Changed t.external (libSpill u) (ChildSlots s) :=
    (init.widen (by unfold SpanAt ChildSlots; intros; omega)).trans
      ((spill room).widen (by unfold SpanAt ChildSlots; intros; omega))
  have retaddr : stackTop u = pcAt j := by
    change memLoad u.external (stackPtr u) 64 = _
    rw [w.sp,w.slot]
  refine ⟨⟨w.ready,w.rip,p.wide,ok.code found⟩,
    libLayout room ok (by rw [retaddr]; exact target) found,by rw [retaddr]; exact safe,?_,?_⟩
  · intro a r text mem ne input
    have := input.lo
    have := input.hi
    have live : Loaded a.external := mem.symm ▸ d.live p.loaded
    rw [w.keep r (by simpa using ne)]
    exact ⟨live.bytes (mem.symm ▸ d.bytes input.bytes
      (by simp only [List.length_append,List.length_cons,List.length_nil]; omega)
      (by unfold ChildSlots; simp only [List.length_append,List.length_cons,List.length_nil]; intros; omega))
      (.inr (.inr (.inl (by simp only [List.length_append,List.length_cons,List.length_nil]; omega)))),input.clean⟩
  · intro v z ret walk
    have saved : ∀ r ∈ preserved, gpr v r = gpr t r := by
      intro r hr
      have ne : r ≠ 4 := (show ∀ r ∈ preserved, r ≠ 4 by decide) _ hr
      exact (ret.saved _ hr).trans (w.keep _ (by simpa using ne))
    have ch : Changed t.external v.external (ChildSlots s) := ret.mem.symm ▸ d
    have path := p.cert.join (.cons edge walk)
    refine ⟨⟨⟨p.args,ret.ready,ret.rip.trans retaddr,p.wide,path.forget,p.delta.trans (ch.widen ?_),
      (saved 5 (by decide)).trans p.bp,?_⟩,p.safe,path⟩,saved⟩
    · intro j h; left; unfold ChildSlots at h; omega
    · rw [ret.sp,w.sp,pushAddr,BitVec.sub_add_cancel,p.sp]

variable [StackModel σ]

theorem Frame.strlen (p : Frame s t 0x4638 Nowhere) (w : Pushed t u 0xc8 (pcAt 0x463d))
    (edge : CertStep t u) (input : CText t.external (gpr t 7) bs) :
    ∃ v, Frame s v 0x463d Nowhere ∧ gpr v 0 = BitVec.ofNat 64 bs.length ∧
      ∀ r ∈ preserved, gpr v r = gpr t r := by
  obtain ⟨site,layout,safe,src,finish⟩ := p.library w edge Ulib.strlenFound
    (Nat.lt_of_lt_of_le (by decide) p.wide) (by decide)
  obtain ⟨v,ret,walk⟩ := certStrlenRet (xs := bs) site layout
    (fun _ m => src (r := 7) m (by decide) input) safe
  obtain ⟨q,keep⟩ := finish ret (DecoderScope.ofLow ret.path walk)
  exact ⟨v,q,ret.value,keep⟩

theorem Frame.strcmp (p : Frame s t 0x4692 Nowhere) (cmp : HighStrcmp)
    (w : Pushed t u 0xe0 (pcAt 0x4697)) (edge : CertStep t u)
    (left : CText t.external (gpr t 7) xs) (right : CText t.external (gpr t 6) ys) :
    ∃ v, Frame s v 0x4697 Nowhere ∧ (dword v 0 = 0 ↔ xs = ys) ∧
      ∀ r ∈ preserved, gpr v r = gpr t r := by
  obtain ⟨site,layout,safe,src,finish⟩ := p.library w edge Ulib.strcmpFound
    (Nat.lt_of_lt_of_le (by decide) p.wide) (by decide)
  have inputs : ∀ a : X86.State σ, a.external = libSpill u →
      ToolsArgs.CStringAt a (gpr u 7) xs ∧ ToolsArgs.CStringAt a (gpr u 6) ys :=
    fun _ m => ⟨src (r := 7) m (by decide) left,src (r := 6) m (by decide) right⟩
  obtain ⟨v,r,ret,walk,result⟩ := cmp safe site layout inputs
  obtain ⟨q,keep⟩ := finish ret (DecoderScope.ofLow ret.path walk)
  exact ⟨v,q,by rw [dword,ret.value,low32]; exact result,keep⟩

theorem rememberReturn (p : Frame s t 0x46cc P)
    (off : ∀ j, (stackPtr s).toNat ≤ j+48 → j < (stackPtr s).toNat+8 → ¬ P j)
    (result : dword t 14 = BitVec.ofNat 32 n) (small : n < 2^32) :
    ∃ u, Back s u t.external (BitVec.ofNat 64 n) ∧
      Changed s.external u.external (fun j => Spills s 9 j ∨ P j) ∧ CertWalk s u := by
  obtain ⟨a,ha,ga⟩ := x46cc (CertCursor.start (p.site rememberFound))
  obtain ⟨b,hb,gb⟩ := x46cf ha
  have endState : Exiting rememberCode s b 0x46d3 6 t.external (BitVec.ofNat 64 n) := by
    have walk := p.cert.join hb.cert
    refine ⟨⟨hb.toSite,walk.forget,hb.mem,?_,by intros; omega,?_⟩,walk⟩
    · change gpr b 4 = _
      rw [gb,ga]
      change stackPtr t + 8 = _
      rw [p.sp,slotSP,BitVec.sub_add_cancel]
    · rw [gb,ga,result]; exact u32_widen small
  obtain ⟨u,r,walk⟩ := rememberRestore (p.layout off) endState p.safe
  exact ⟨u,r,r.mem.symm ▸ p.total,walk⟩

theorem rememberSame (p : Frame s t 0x46cc Nowhere) (h : Seen s.external seen)
    (result : dword t 14 = BitVec.ofNat 32 n) (small : n < 2^32) :
    ∃ u, RememberDone s u seen seen n ∧ CertWalk s u := by
  obtain ⟨u,r,d,walk⟩ := rememberReturn p (by simp [Nowhere]) result small
  have ch : Changed s.external u.external (Spills s 9) :=
    d.widen (fun _ w => w.resolve_right (by simp [Nowhere]))
  exact ⟨u,⟨by rw [r.mem]; exact r,ch.widen (fun _ h => .inl h),r.mem.symm ▸ p.names h,fun _ => ch⟩,walk⟩

theorem rememberInsert (p : Frame s t 0x46b1 Nowhere) (h : Seen s.external seen)
    (room : seen.length < 137) (str : StringRow s.external i bs)
    (idx : dword t 3 = BitVec.ofNat 32 i) (count : gpr t 0 = BitVec.ofNat 64 seen.length) :
    ∃ u, RememberDone s u seen (seen ++ [bs]) 1 ∧ CertWalk s u := by
  have c : idCount.toNat = 0x1008a7744 := rfl
  have idc : (0x1008a7744 : Word) = idCount := rfl
  have sl := idSlot_nat (i := seen.length) (by omega)
  have := p.args.room.1
  obtain ⟨a,ha,ga⟩ := x46b1 (CertCursor.start (p.site rememberFound))
  rw [count,rowStep,u32_narrow] at ga
  have pa : Frame s a 0x46b4 (RememberWrites seen.length) :=
    (p.later ha (by rw [ga]; rfl) (by rw [ga]; rfl)).widen (by simp [Nowhere])
  obtain ⟨b,wb,cb⟩ := x46b4 (pa.site rememberFound) (pa.loaded.write (.inr (.inr (.inl (by decide)))))
  rw [idc] at wb
  obtain ⟨pb,db,reg⟩ := pa.store wb cb (.inr (.inr (.inl (by decide))))
    (fun _ h => .inr (.inl h))
  have newCount : dword a 1 = BitVec.ofNat 32 (seen.length+1) := by rw [dword,ga]; exact low32 _
  rw [newCount] at reg
  have old : dword b 0 = BitVec.ofNat 32 seen.length := by
    have old' : gpr b 0 = BitVec.ofNat 64 seen.length := by rw [wb.regs,ga]; exact count
    rw [dword,old',u32_narrow]
  obtain ⟨d,hd,gd⟩ := x46ba (CertCursor.start (pb.site rememberFound))
  rw [old,u32_widen (by omega)] at gd
  obtain ⟨e,he,ge⟩ := x46bc hd
  have pe := pb.later he (by rw [ge,gd]; rfl) (by rw [ge,gd]; rfl)
  have addr : gpr e 1 + (gpr e 0 <<< (2 : Nat)) + 0 = idSlot seen.length := by rw [ge,gd]; rfl
  obtain ⟨f,wf,cf⟩ := x46c3 (pe.site rememberFound) (by rw [addr]; exact pe.loaded.write (idSlot_area room))
  rw [addr] at wf
  obtain ⟨pf,df,saved⟩ := pe.store wf cf (idSlot_area room)
    (fun _ h => .inr (.inr ⟨room,h⟩))
  have id : dword e 3 = BitVec.ofNat 32 i := by rw [dword,ge,gd,wb.regs,ga]; exact idx
  rw [id] at saved
  rw [he.mem] at df
  have delta : Changed a.external f.external (RememberWrites seen.length) :=
    (db.widen (fun _ h => .inl h)).trans (df.widen (fun _ h => .inr ⟨room,h⟩))
  have r := (p.names h)
  have names : Seen f.external (seen ++ [bs]) :=
    (show Seen a.external seen from ha.mem.symm ▸ r).extend
      (ha.mem.symm ▸ p.string str) room delta
      ((df.load _ _ (by omega) (by unfold SpanAt; intros; omega)).trans reg) saved
  obtain ⟨g,hg,gg⟩ := x46c6 (CertCursor.start (pf.site rememberFound))
  have pg := pf.later hg (by rw [gg]; rfl) (by rw [gg]; rfl)
  have off : ∀ j, (stackPtr s).toNat ≤ j+48 → j < (stackPtr s).toNat+8 →
      ¬ RememberWrites seen.length j := by
    intro j lo hi w
    have := w.bounds
    omega
  obtain ⟨u,res,ch,walk⟩ := rememberReturn (n := 1) pg off (by rw [dword,gg]; rfl) (by decide)
  refine ⟨u,⟨by rw [res.mem]; exact res,ch,(res.mem.trans hg.mem).symm ▸ names,?_⟩,walk⟩
  intro eq
  have := congrArg List.length eq
  rw [List.length_append,List.length_cons,List.length_nil] at this
  omega

end JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked.Remember
