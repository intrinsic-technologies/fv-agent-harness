import Harness.Proofs.HighProjectFrame
import Harness.Proofs.HighProjectLoopOps

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000
namespace JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked.Project
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open _root_.JobChannel.Harness
open Transport (CertCursor CertWalk SafeReturn)
open Projection (Slots tallyStep carry edge LocalStep Apart)
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
  {s t u : X86.State σ} {i j k a pc : Nat} {x : Word}
  {raw bs : Bytes} {chunks : List Bytes}

variable {P : Nat → Prop} {c : Region} {n : Nat}
  {seen : List Bytes} {items : List Item} {tab : Table} {f : Fields.Index}
  {cnt : Nat} {total : BitVec 32}

variable [Separate σ]

theorem countGuard (p : At s t 0x39a6 tab seen items)
    (step : memLoad t.external (frameAt s 72) 64 = BitVec.ofNat 64 cnt) (le : cnt ≤ 128) :
    ∃ u, At s u (if cnt == 128 then 0x3fa9 else 0x39b3) tab seen items ∧
      u.external = t.external := by
  obtain ⟨b,hb,gb,fb⟩ := x39a6 (CertCursor.start (p.site itemFound)) (p.read 72 4 (by decide) (by decide))
  have atCnt : memLoad t.external (gpr t 5 + (-72#64)) 32 = BitVec.ofNat 32 cnt := by
    rw [p.bp,Fields.truncLoad]; exact (congrArg (BitVec.setWidth 32) step).trans u32_narrow
  obtain ⟨u,hu,gu⟩ := x39ad hb
  rw [fb,atCnt,show (0x80 : BitVec 32) = BitVec.ofNat 32 128 from rfl,
    Fields.beq32 (by omega) (by decide)] at hu
  exact ⟨u,p.later hu (by rw [gu,gb]) (by rw [gu,gb]) (by rw [gu,gb]) (by rw [gu,gb]) (by rw [gu,gb]),hu.mem⟩

theorem sum (p : At s t 0x3e3e tab seen items) (h : Slots s t.external raw tab a i cnt total chunks)
    (bound : cnt < 128) (lt : i < (tab.row a).next) :
    ∃ u, At s u 0x3e62 tab seen items ∧ u.external = t.external ∧
      gpr u 0 = BitVec.ofNat 64 (cnt+1) ∧ gpr u 1 = rowIndex i ∧
      dword u 6 = tallyStep t.external i cnt total := by
  have := p.table.top a h.pos h.live
  have := p.table.bound
  obtain ⟨b,hb,gb⟩ := x3e3e (CertCursor.start (p.site moreFound)) (p.read 72 8 (by decide) (by decide))
  have step : memLoad t.external (gpr t 5 + (-72#64)) 64 = BitVec.ofNat 64 cnt := by
    rw [p.bp]; exact h.step
  rw [step] at gb
  obtain ⟨c,hc,gc,fc⟩ := x3e42 hb
  have count : dword b 0 = BitVec.ofNat 32 cnt := by rw [dword,gb]; exact u32_narrow
  rw [count,u32_nat (by omega)] at fc
  obtain ⟨d,hd,gd,fd⟩ := x3e45 hc
  have num : gpr c 0 = BitVec.ofNat 64 cnt := by rw [gc,gb]; rfl
  rw [num,show BitVec.ofNat 64 cnt + 0x1 = BitVec.ofNat 64 (cnt+1) from
    (BitVec.ofNat_add cnt 1).symm,u32_narrow,u32_widen (by omega)] at gd
  have pd := p.later hd (by rw [gd,gc,gb]; rfl) (by rw [gd,gc,gb]; rfl) (by rw [gd,gc,gb]; rfl) (by rw [gd,gc,gb]; rfl) (by rw [gd,gc,gb]; rfl)
  obtain ⟨e,he,ge,fe⟩ := x3e48 hd (pd.read 48 4 (by decide) (by decide))
  have idx : memLoad d.external (gpr d 5 + (-48#64)) 32 = BitVec.ofNat 32 i := by
    rw [hd.mem,pd.bp]; exact h.index
  rw [idx,u32_widen (by omega)] at ge
  obtain ⟨f,hf,gf,ff⟩ := x3e4b he
  have cur : gpr e 1 = BitVec.ofNat 64 i := by rw [ge]; rfl
  rw [cur,show (0 : Word) = 0#64 from rfl,rowAddress] at gf
  have pf := p.later hf (by rw [gf,ge,gd,gc,gb]; rfl) (by rw [gf,ge,gd,gc,gb]; rfl) (by rw [gf,ge,gd,gc,gb]; rfl) (by rw [gf,ge,gd,gc,gb]; rfl) (by rw [gf,ge,gd,gc,gb]; rfl)
  obtain ⟨g,hg,gg,fg⟩ := x3e4f hf (pf.read 56 4 (by decide) (by decide))
  have size : memLoad f.external (gpr f 5 + (-56#64)) 32 = total := by
    rw [hf.mem,pf.bp]; exact h.amount
  rw [size] at gg
  obtain ⟨r,hr,gr⟩ := x3e52 hg
  have amt : dword g 6 = total := by rw [dword,gg]; exact low32 _
  have bit : (CoreTransfer.status g).CF = decide (cnt < 1) := by
    change cond g 2 = _
    rw [fg,ff,fe,fd,fc]; rfl
  rw [amt,bit,carry] at gr
  obtain ⟨q,hq,gq⟩ := x3e55 hr
  have idx' : gpr q 1 = rowIndex i := by rw [gq,gr,gg,gf]; rfl
  have table : gpr q 12 = values := by rw [gq,gr,gg]; exact pf.rows
  obtain ⟨y,hy,gy⟩ := x3e58 hq (by
    rw [idx',table]; have live : Loaded q.external := hq.mem.symm ▸ p.loaded
    exact live.read (cell_area (i := i) (k := 16) (by omega) (by decide)))
  have amt' : dword q 6 = total + BitVec.ofNat 32 (if cnt = 0 then 0 else 1) := by
    rw [dword,gq,gr]; exact low32 _
  rw [amt',idx',table,hq.mem] at gy
  have idx'' : gpr y 1 = rowIndex i := by rw [gy]; exact idx'
  have table' : gpr y 12 = values := by rw [gy]; exact table
  obtain ⟨u,hu,gu⟩ := x3e5d hy (by
    rw [idx'',table']; have live : Loaded y.external := hy.mem.symm ▸ p.loaded
    exact live.read (cell_area (i := i) (k := 12) (by omega) (by decide)))
  rw [idx'',table',hy.mem] at gu
  refine ⟨u,p.later hu (by rw [gu,gy,gq,gr,gg,gf,ge,gd,gc,gb]; rfl) (by rw [gu,gy,gq,gr,gg,gf,ge,gd,gc,gb]; rfl) (by rw [gu,gy,gq,gr,gg,gf,ge,gd,gc,gb]; rfl) (by rw [gu,gy,gq,gr,gg,gf,ge,gd,gc,gb]; rfl) (by rw [gu,gy,gq,gr,gg,gf,ge,gd,gc,gb]; rfl),hu.mem,
    by rw [gu,gy,gq,gr,gg,gf,ge,gd]; rfl,by rw [gu]; exact idx'',?_⟩
  rw [dword,gu]
  change ((_ - _ : BitVec 32).setWidth 64).setWidth 32 = _
  rw [low32,dword,gy]
  change ((_ : BitVec 32).setWidth 64).setWidth 32 - _ = _
  rw [low32]; rfl

theorem advance (p : At s t 0x3e62 tab seen items)
    (h : Slots s t.external raw tab a i cnt total chunks)
    (pos : 0 < i) (lt : i < (tab.row a).next)
    (num : gpr t 0 = BitVec.ofNat 64 (cnt+1)) (idx : gpr t 1 = rowIndex i)
    (sz : dword t 6 = tallyStep t.external i cnt total) :
    ∃ u, At s u (edge tab a i) tab seen items ∧
      Slots s u.external raw tab a (tab.row i).next (cnt+1) (tallyStep t.external i cnt total) chunks := by
  have := p.args.depth
  have := p.args.room.2
  have := p.args.localNat 144 (by decide)
  have := p.args.localNat 48 (by decide)
  have := p.args.localNat 56 (by decide)
  have := p.args.localNat 72 (by decide)
  have := p.table.top a h.pos h.live
  have := p.table.bound
  have := h.live
  have := p.table.top i pos (by omega)
  have link := (p.table.link i pos (by omega)).next
  have step := h.tally.step lt (by omega) (by omega) link
  obtain ⟨b,wb⟩ := x3e62 (p.site moreFound) (p.localWrite 56 (by decide) (by decide))
  obtain ⟨qb,db,len⟩ := p.localPut 56 wb (by rw [p.bp]; rfl) (by decide) (by decide) (by decide) (by decide)
  have pb := p.store qb wb db (by unfold SpanAt LocalStep; intros; omega)
  have addr : gpr b 12 + (gpr b 1 <<< (2 : Nat)) + 4 = cell i 4 := by rw [pb.rows,wb.regs,idx]; rfl
  obtain ⟨c,hc,gc⟩ := x3e65 (CertCursor.start (pb.site moreFound)) (by
    rw [addr]; exact pb.loaded.read (cell_area (by omega) (by decide)))
  have next := (pb.table.link i pos (by omega)).next
  unfold field32 at next
  rw [addr,next,u32_widen (by omega)] at gc
  have pc := pb.later hc (by rw [gc]; rfl) (by rw [gc]; rfl) (by rw [gc]; rfl) (by rw [gc]; rfl) (by rw [gc]; rfl)
  obtain ⟨d,wd⟩ := x3e6a (pc.site moreFound) (pc.localWrite 72 (by decide) (by decide))
  obtain ⟨qd,dd,count⟩ := pc.localPut 72 wd (by rw [pc.bp]; rfl) (by decide) (by decide) (by decide) (by decide)
  have pd := pc.store qd wd dd (by unfold SpanAt LocalStep; intros; omega)
  rw [hc.mem] at dd
  have cnt' : memLoad d.external (frameAt s 72) 64 = BitVec.ofNat 64 (cnt+1) := by
    rw [count,gc,wb.regs]; exact num
  have ptr := (db.load (frameAt s 144) 64 (by omega) (by unfold SpanAt; intros; omega)).trans h.stop
  have ptr' := (dd.load (frameAt s 144) 64 (by omega) (by unfold SpanAt; intros; omega)).trans ptr
  obtain ⟨e,he,ge⟩ := x3e6e (CertCursor.start (pd.site moreFound)) (pd.read 144 8 (by decide) (by decide))
  have bound : memLoad d.external (gpr d 5 + (-144#64)) 64 = cell a 4 := by rw [pd.bp]; exact ptr'
  rw [bound] at ge
  have pe := pd.later he (by rw [ge]; rfl) (by rw [ge]; rfl) (by rw [ge]; rfl) (by rw [ge]; rfl) (by rw [ge]; rfl)
  obtain ⟨f,wf⟩ := x3e75 (pe.site moreFound) (pe.localWrite 48 (by decide) (by decide))
  obtain ⟨qf,df,start⟩ := pe.localPut 48 wf (by rw [pe.bp]; rfl) (by decide) (by decide) (by decide) (by decide)
  have pf := pe.store qf wf df (by unfold SpanAt LocalStep; intros; omega)
  rw [he.mem] at df
  have id : dword e 1 = BitVec.ofNat 32 (tab.row i).next := by
    rw [dword,ge,wd.regs,gc]; exact u32_narrow
  have goal : gpr f 0 + 0 = cell a 4 := by
    rw [wf.regs,ge]; exact BitVec.add_zero _
  obtain ⟨g,hg,gg,fg⟩ := x3e78 (CertCursor.start (pf.site moreFound)) (by
    rw [goal]; exact pf.loaded.read (cell_area (by omega) (by decide)))
  obtain ⟨u,hu,gu⟩ := x3e7a hg
  have last := (pf.table.link a h.pos h.live).next
  unfold field32 at last
  have reg : dword f 1 = BitVec.ofNat 32 (tab.row i).next := by rw [dword,wf.regs]; exact id
  rw [fg,goal,last,reg,u32_nat (by omega),u32_nat (by omega)] at hu
  simp only [decide_eq_true_eq] at hu
  have delta : Changed t.external f.external
      (fun j => SpanAt (frameAt s 56) 4 j ∨ SpanAt (frameAt s 72) 8 j ∨ SpanAt (frameAt s 48) 4 j) :=
    ((db.widen (fun _ h => .inl h)).trans (dd.widen (fun _ h => .inr (.inl h)))).trans
      (df.widen (fun _ h => .inr (.inr h)))
  have sz' := (dd.load (frameAt s 56) 32 (by omega) (by unfold SpanAt; intros; omega)).trans (len.trans sz)
  refine ⟨u,pf.later hu (by rw [gu,gg]) (by rw [gu,gg]) (by rw [gu,gg]) (by rw [gu,gg]) (by rw [gu,gg]),?_⟩
  rw [hu.mem]
  exact ⟨h.pins.move p.args delta (by unfold Apart SpanAt; intros; omega),h.pos,h.live,h.bound,
    (df.load _ _ (by omega) (by unfold SpanAt; intros; omega)).trans ptr',start.trans id,
    (df.load _ _ (by omega) (by unfold SpanAt; intros; omega)).trans sz',
    (df.load _ _ (by omega) (by unfold SpanAt; intros; omega)).trans cnt',
    step.move (by omega) delta (by unfold TableAway SpanAt; intros; omega)⟩

theorem backEdge (p : At s t 0x3e3e tab seen items)
    (h : Slots s t.external raw tab a i cnt total chunks)
    (bound : cnt < 128) (pos : 0 < i) (lt : i < (tab.row a).next) :
    ∃ u z, At s u (edge tab a i) tab seen items ∧
      Slots s u.external raw tab a (tab.row i).next (cnt+1) z chunks := by
  obtain ⟨b,pb,mem,num,idx,sz⟩ := sum p h bound lt
  rw [← mem] at sz
  obtain ⟨u,pu,data⟩ := advance pb (mem.symm ▸ h) pos lt num idx sz
  exact ⟨u,_,pu,data⟩

end JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked.Project
