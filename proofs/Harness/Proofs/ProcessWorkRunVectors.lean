import Harness.Proofs.ProcessWorkRunArgv
import Harness.Proofs.ProcessWorkRunArguments
import Harness.Proofs.ProcessWorkRunWrapper
import Harness.Proofs.ProcessResultsEpilogue
import Harness.Proofs.ProcessWorkRunWire
import Harness.Proofs.ProcessToolsTemplate
import Harness.Proofs.ToolsRun

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 32768
set_option maxHeartbeats 2800000
namespace Harness.Proofs.ProcessWorkRun
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.HTTPS.Agent JobChannel.Harness ToolsShared ToolsEffects
open JobChannel.Controller (word natWord)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

variable {s t : CPU} {a : Tools.Action} {fp v : Word} {i j k : Nat}

structure Inherited (a : Tools.Action) (s : CPU) : Prop where
  image : Loaded s.external
  low : 0x103ef0408 ≤ (stackPtr s).toNat
  space : ProcessResults.StackRoom s
  bp : gpr s 5 = stackPtr s + 0xc0
  writer : memLoad s.external (gpr s 5 + (-44#64)) 32 = 3
  script : Resident s.external 0x10002c0d0 (ToolsArgs.outputs a).first
  argv : ProcessTools.ArgvWords s.external

structure Copying (a : Tools.Action) (fp : Word) (s : CPU) (i : Nat) : Prop where
  site : Binary.Site body209a s i
  image : Loaded s.external
  template : ProcessTools.ArgvWords s.external
  script : Resident s.external 0x10002c0d0 (a.first.bytes ++ [0])
  size : a.first.bytes.length ≤ 255
  frame : gpr s 5 = fp
  low : 0x103ef0000 + 192 ≤ fp.toNat
  high : fp.toNat ≤ 0x103ff0000

private theorem addr (h : Copying a fp s i) (bound : k ≤ 192) :
    (slotAt fp k).toNat = fp.toNat - k := by
  have := h.low
  rw [slotAt,← BitVec.sub_eq_add_neg]
  exact (sub_nat (x := fp) (v := word k) (by rw [natWord (by omega)]; omega)).trans
    (by rw [natWord (by omega)])

private theorem writable (h : Copying a fp s i) (low : 8 ≤ k := by decide)
    (hi : k ≤ 192 := by decide) : DataWritable s (slotAt fp k) 8 := by
  have := h.low
  have := h.high
  exact h.image.write (.inr (by rw [addr h hi]; omega))

private theorem advanceCopy (h : Copying a fp s i) (p : ToolsTrace.Cursor body209a s t j)
    (bp : gpr t 5 = gpr s 5) : Copying a fp t j := by
  refine ⟨p.toSite,?_,?_,?_,h.size,bp.trans h.frame,h.low,h.high⟩
  · rw [p.mem]; exact h.image
  · rw [p.mem]; exact h.template
  · rw [p.mem]; exact h.script

private theorem save (h : Copying a fp s i) (p : ToolsTrace.PutBlock s t j (slotAt fp k) v)
    (upper : 8 ≤ k ∧ k ≤ 192 := by decide) :
    Copying a fp t j ∧ memLoad t.external (slotAt fp k) 64 = v ∧
      ∀ n, 8 ≤ n → n ≤ 192 → (k+8 ≤ n ∨ n+8 ≤ k) →
        memLoad t.external (slotAt fp n) 64 = memLoad s.external (slotAt fp n) 64 := by
  have := h.low
  have := h.high
  have here := addr h upper.2
  have d : Changed s.external t.external (SpanAt (slotAt fp k) 8) := by
    rw [p.mem]
    exact change _ _ _ (by omega)
  have image := d.live h.image
  have next : Binary.Site body209a t j :=
    ⟨p.ready,p.rip,h.site.wide,image.code body209aFound⟩
  have path : (0x10002c0d0 : Word).toNat + (a.first.bytes ++ [0]).length ≤ 0x10002c1d0 := by
    change 0x10002c0d0 + _ ≤ _
    rw [List.length_append,List.length_singleton]
    have := h.size
    omega
  refine ⟨⟨next,image,h.template.kept d (by unfold SpanAt; intros; omega),
    d.bytes h.script (by omega) (by unfold SpanAt; intros; omega),
    h.size,by rw [p.regs,h.frame],h.low,h.high⟩,?_,?_⟩
  · rw [p.mem]
    exact h.image.self _ v (.inr (by omega)) (by decide) (by decide)
  · intro n lo hi apart
    have := addr h hi
    exact d.load _ _ (by omega) (by unfold SpanAt; intros; omega)

theorem copyVectors (h : Copying a fp s 0x20f2) :
    ∃ t, ToolsTrace.LocalPath body209a s t ∧ Binary.Site body209a t 0x2141 ∧
      gpr t 0 = 23 ∧ gpr t 7 = 0x10000317f ∧ Vectors t a ∧
      gpr t 4 = gpr s 4 ∧ gpr t 5 = fp := by
  obtain ⟨x,px,ex,sx,bx⟩ := Argv.nullArg h.site (h.image.read (by unfold Area; decide))
  have hx := advanceCopy h px bx
  obtain ⟨b,pb⟩ := Argv.store20f9 hx.site (by rw [hx.frame]; exact writable (k := 176) hx)
  have ab := pb.path px
  have z : gpr x 0 = 0 := by
    rw [ex]
    change memLoad s.external (pcAt 0xc0b0) 64 = 0
    rw [h.template 0xc0b0 (by decide),execData.2.2.1]; rfl
  rw [hx.frame,z] at pb
  obtain ⟨hb,zb,_⟩ := save (k := 176) hx pb
  obtain ⟨c,pc,ec,sc,bc⟩ := Argv.pathArg hb.site (hb.image.read (by unfold Area; decide))
  have hc := advanceCopy hb pc bc
  obtain ⟨d,pd⟩ := Argv.store2107 hc.site (by rw [hc.frame]; exact writable (k := 184) hc)
  have cd := pd.path pc
  have path : gpr c 0 = 0x10002c0d0 := by
    rw [ec]
    change memLoad b.external (pcAt 0xc0a8) 64 = _
    rw [hb.template 0xc0a8 (by decide),execData.2.1]; rfl
  rw [hc.frame,path] at pd
  obtain ⟨hd,vd,kd⟩ := save (k := 184) hc pd
  obtain ⟨e,pe,ee,se,be⟩ := Argv.compilerArg hd.site (hd.image.read (by unfold Area; decide))
  have he := advanceCopy hd pe be
  obtain ⟨f,pf⟩ := Argv.store2115 he.site (by rw [he.frame]; exact writable (k := 192) he)
  have ef := pf.path pe
  have compiler : gpr e 0 = 0x1000031f4 := by
    rw [ee]
    change memLoad d.external (pcAt 0xc0a0) 64 = _
    rw [hd.template 0xc0a0 (by decide),execData.1]; rfl
  rw [he.frame,compiler] at pf
  obtain ⟨hf,vf,kf⟩ := save (k := 192) he pf
  obtain ⟨g,pg⟩ := Argv.store211c hf.site (by rw [hf.frame]; exact writable (k := 136) hf)
  have fg := pg.path hf.site.tracked
  rw [hf.frame] at pg
  obtain ⟨hg,vg,kg⟩ := save (k := 136) hf pg
  obtain ⟨t,pt,nr,file,argv,env,st,bt⟩ := Argv.execveArgs hg.site
  rw [hg.frame] at argv env
  change gpr t 6 = slotAt fp 192 at argv
  change gpr t 2 = slotAt fp 136 at env
  have final := advanceCopy hg pt bt
  refine ⟨t,ab.join (cd.join (ef.join (fg.join pt.route))),pt.toSite,nr,file,
    ⟨final.image,final.script,?_,?_,?_,?_,?_,?_⟩,?_,final.frame⟩
  · have := h.low
    have := h.high
    rw [argv]
    exact .inr (by rw [addr h (by decide : 192 ≤ 192)]; omega)
  · have := h.low
    have := h.high
    rw [env]
    exact .inr (by rw [addr h (by decide : 136 ≤ 192)]; omega)
  · rw [pt.mem,argv,kg 192 (by decide) (by decide) (by decide),vf]
  · have a1 : slotAt fp 192 + 8 = slotAt fp 184 := by unfold slotAt; rw [BitVec.add_assoc]; rfl
    rw [pt.mem,argv,a1,kg 184 (by decide) (by decide) (by decide),
      kf 184 (by decide) (by decide) (by decide),pe.mem,vd]
  · have a2 : slotAt fp 192 + 16 = slotAt fp 176 := by unfold slotAt; rw [BitVec.add_assoc]; rfl
    rw [pt.mem,argv,a2,kg 176 (by decide) (by decide) (by decide),
      kf 176 (by decide) (by decide) (by decide),pe.mem,
      kd 176 (by decide) (by decide) (by decide),pc.mem,zb]
  · rw [pt.mem,env,vg]; rfl
  · rw [st,pg.regs,pf.regs,se,pd.regs,sc,pb.regs,sx]

theorem Inherited.same (h : Inherited a s) (mem : t.external = s.external)
    (sp : stackPtr t = stackPtr s) (bp : gpr t 5 = gpr s 5) : Inherited a t := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · rw [mem]; exact h.image
  · rw [sp]; exact h.low
  · rw [ProcessResults.StackRoom,sp]; exact h.space
  · rw [bp,sp,h.bp]
  · rw [mem,bp]; exact h.writer
  · rw [mem]; exact h.script
  · rw [mem]; exact h.argv

theorem Inherited.site (h : Inherited a s) (ready : ReadyToStep s)
    (ip : s.RIP = pcAt i) : Binary.Site body209a s i :=
  ⟨ready,ip,ToolsShared.wide,h.image.code body209aFound⟩

private theorem writerAddr (h : Inherited a s) :
    (gpr s 5 + (-44#64)).toNat = (stackPtr s).toNat + 148 := by
  rw [h.bp,BitVec.add_assoc]
  change (bump (stackPtr s) 148).toNat = _
  have := h.space.2
  exact bump_nat _ _ (by omega)

private theorem writerRead (h : Inherited a s) :
    DataReadable s (gpr s 5 + (-44#64)) 4 := by
  have := writerAddr h
  have := h.low
  have := h.space.2
  exact h.image.read (.inr (by omega))

private theorem pushRoom (h : Inherited a s) : DataWritable s (pushAddr s) 8 := by
  have := h.low
  have := h.space.2
  have addr : (pushAddr s).toNat = (stackPtr s).toNat - 8 :=
    sub_nat (by change 8 ≤ _; omega)
  exact h.image.write (.inr (by omega))

theorem Inherited.stdout (h : Inherited a s) (start : Binary.Site body209a s 0x20a5) :
    ∃ c x t, Guard s t ∧ Inherited a c ∧ Wrapper.Frame c x t 0x20b8 ∧
      gpr t 0 = 28 ∧ gpr t 7 = 3 ∧ gpr t 6 = 1 := by
  obtain ⟨c,path,num,fd,dst,sp,bp⟩ := Wire.dupStdout start (writerRead h)
  have saved := h.same path.mem sp bp
  obtain ⟨x,pushed⟩ := Wire.call20b3 path.toSite (pushRoom saved)
  obtain ⟨t,go,frame⟩ := Wrapper.enter (by unfold ProcessTools.OffGate; rw [path.rip]; decide)
    pushed saved.image saved.low (by have := saved.space.2; omega) (by decide)
  refine ⟨c,x,t,(guarded path.route).join go,saved,frame,frame.number.trans num,?_,
    frame.arg1.trans dst⟩
  rw [frame.arg0,fd,h.writer]
  rfl

theorem Inherited.stderr (h : Inherited a s) (start : Binary.Site body209a s 0x20bd) :
    ∃ c x t, Guard s t ∧ Inherited a c ∧ Wrapper.Frame c x t 0x20d0 ∧
      gpr t 0 = 28 ∧ gpr t 7 = 3 ∧ gpr t 6 = 2 := by
  obtain ⟨c,path,num,fd,dst,sp,bp⟩ := Wire.dupStderr start (writerRead h)
  have saved := h.same path.mem sp bp
  obtain ⟨x,pushed⟩ := Wire.call20cb path.toSite (pushRoom saved)
  obtain ⟨t,go,frame⟩ := Wrapper.enter (by unfold ProcessTools.OffGate; rw [path.rip]; decide)
    pushed saved.image saved.low (by have := saved.space.2; omega) (by decide)
  refine ⟨c,x,t,(guarded path.route).join go,saved,frame,frame.number.trans num,?_,
    frame.arg1.trans dst⟩
  rw [frame.arg0,fd,h.writer]
  rfl

theorem Inherited.afterDup {x u : CPU} (h : Inherited a s)
    (frame : Wrapper.Frame s x t i) (under : Tools.UnderWork a.tool a.first)
    (ready : ReadyToStep u) (ip : u.RIP = pcAt 0x225f)
    (sp : stackPtr u = stackPtr t) (mem : u.external = t.external)
    (small : (pcAt i).toNat < memoryLimit Mem := by decide) :
    ∃ z, Guard u z ∧ Binary.Site body209a z i ∧ Inherited a z ∧ gpr z 0 = gpr u 0 := by
  have untouched : Changed t.external u.external (fun _ => False) := by
    rw [mem]
    exact .refl
  obtain ⟨z,go,ok,atZ,eq,stack,bp,result,_⟩ :=
    frame.leave small ready ip sp untouched (by simp)
  have delta : Changed s.external z.external (Spills s 2) := by
    rw [eq,mem]
    exact frame.writes
  have := h.low
  have := h.space.2
  have := writerAddr h
  have bound : (ToolsArgs.outputs a).first.length ≤ 256 := by
    change (a.first.bytes ++ [0]).length ≤ 256
    have := under.1
    rw [List.length_append,List.length_singleton]
    omega
  have base : (0x10002c0d0 : Word).toNat = 0x10002c0d0 := rfl
  have saved : Inherited a z := by
    refine ⟨delta.live h.image,by rw [stack]; exact h.low,
      by rw [ProcessResults.StackRoom,stack]; exact h.space,
      by rw [bp,stack,h.bp],?_,delta.bytes h.script (by omega) (by unfold Spills; intros; omega),
      h.argv.kept delta (by unfold Spills; intros; omega)⟩
    rw [bp,delta.load _ _ (by omega) (by unfold Spills; intros; omega),h.writer]
  exact ⟨z,go,saved.site ok atZ,saved,result⟩

theorem Inherited.shut (h : Inherited a s) (start : Binary.Site body209a s 0x20e3) :
    ∃ t, Guard s t ∧ Binary.Site body209a t 0x20f0 ∧ Inherited a t ∧
      gpr t 0 = 5 ∧ gpr t 7 = 3 := by
  obtain ⟨x,px,fd,sp,bp⟩ := Wire.writerNumber start (writerRead h)
  have three : gpr x 7 = 3 := by rw [fd,h.writer]; rfl
  obtain ⟨y,py,keep⟩ := Wire.skipClose px.toSite
  have test : decide ((dword x 7).toInt < (0x3#32).toInt) = false := by
    rw [dword,three]
    decide
  rw [test] at py
  obtain ⟨t,pt,num,arg,stack,base⟩ := Wire.childCloseWrite py.toSite
  have path := (px.join py).join pt
  refine ⟨t,guarded path.route,pt.toSite,h.same path.mem ?_ ?_,num,?_⟩
  · change gpr t 4 = gpr s 4
    rw [stack,keep,sp]
  · rw [base,keep,bp]
  · rw [arg,keep,three]

theorem Inherited.execArgs (h : Inherited a s) (start : Binary.Site body209a s 0x20f2)
    (under : Tools.UnderWork a.tool a.first) :
    ∃ t, Guard s t ∧ Binary.Site body209a t 0x2141 ∧ gpr t 0 = 23 ∧
      gpr t 7 = 0x10000317f ∧ Vectors t a ∧ ProcessResults.StackRoom t ∧
      0x103ef0408 ≤ (stackPtr t).toNat ∧
      gpr t 5 = stackPtr t + 0xc0 := by
  have := h.low
  have := h.space.2
  have addr : (gpr s 5).toNat = (stackPtr s).toNat + 192 := by
    rw [h.bp]
    exact bump_nat _ 192 (by omega)
  have ctx : Copying a (gpr s 5) s 0x20f2 :=
    ⟨start,h.image,h.argv,h.script,under.1,rfl,by omega,by omega⟩
  obtain ⟨t,path,ip,num,file,vectors,sp,bp⟩ := copyVectors ctx
  have stack : stackPtr t = stackPtr s := sp
  exact ⟨t,guarded path,ip,num,file,vectors,by rw [ProcessResults.StackRoom,stack]; exact h.space,
    by rw [stack]; exact h.low,by rw [bp,h.bp,stack]⟩

end Harness.Proofs.ProcessWorkRun
