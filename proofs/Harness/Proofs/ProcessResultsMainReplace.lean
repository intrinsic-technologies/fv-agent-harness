import Harness.Proofs.ProcessResultsMainSpec

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

namespace JobChannel.HTTPS.Agent.ProcessResults.Main
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared Harness.Spec.Headline
open ToolsElf (outputCode outputFound headerAddr)
open _root_.JobChannel.Harness (Frame)
open ProcessTools (OffGate)

variable {s t u : CPU} {f : Frame}

theorem safe {c : Region} (h : ToolsTrace.LocalPath c s t)
    (bounds : ToolIO.dispatchPC.toNat < (pcAt c.base).toNat ∨
      (pcAt c.base).toNat + c.bytes.length ≤ ToolIO.toolArgsReturnPC.toNat := by decide) :
    ProcessTools.Path OffGate s t := by
  have lt : ToolIO.toolArgsReturnPC.toNat < ToolIO.dispatchPC.toNat := by decide
  induction h with
  | nil => exact .nil _
  | cons mem step _ ih =>
    refine .cons ?_ step ih
    unfold Member at mem
    constructor <;> intro eq <;> rw [eq] at mem <;> omega

structure Ready (s t : CPU) (f : Frame) : Prop where
  path : ProcessTools.Path OffGate s t
  valid : Validated t f
  descriptor : Descriptor t
  sp : gpr t 4 = gpr s 4
  bp : gpr t 5 = gpr s 5
  flag : gpr t 14 = gpr s 14
  argv : SameArgv s t
  args : gpr t 12 = gpr s 12
  top : stackPtr s = 0x103feff80 →
    memLoad t.external 0x103feffb8 64 = memLoad s.external 0x103feffb8 64

theorem Ready.before (h : Ready t u f) (go : ProcessTools.Path OffGate s t)
    (sp : gpr t 4 = gpr s 4) (bp : gpr t 5 = gpr s 5) (flag : gpr t 14 = gpr s 14)
    (args : gpr t 12 = gpr s 12) (mem : t.external = s.external) : Ready s u f :=
  ⟨go.join h.path,h.valid,h.descriptor,h.sp.trans sp,h.bp.trans bp,h.flag.trans flag,
    (SameArgv.same (s := s) (t := t) mem).trans h.argv,h.args.trans args,
    fun eq => (h.top (sp.trans eq)).trans (by rw [mem])⟩

theorem fixed (p : Binary.Site outputCode s 0x1cb) (buf : Descriptor s) (m : MainStack s) :
    ∃ t, Ready s t replacement := by
  obtain ⟨a,pa,ea⟩ := at1cb p.tracked
  obtain ⟨b,pb,eb⟩ := at1d2 pa
  have sb : stackPtr b = stackPtr s := by
    change gpr b 4 = _
    rw [eb,ea]; rfl
  have before : Descriptor b :=
    ⟨by rw [pb.mem]; exact buf.image,by rw [pb.mem]; exact buf.ptr,by rw [pb.mem]; exact buf.cap⟩
  have rb : ToolsShared.Room b := by rw [ToolsShared.Room,sb]; exact m.room
  obtain ⟨c,c1⟩ := call1d5 pb.toSite (before.image.write (.inr (by
    have low := rb.push
    unfold ToolsShared.Room at rb
    omega)))
  obtain ⟨d,reset⟩ := before.reset rb (by rw [eb,ea]; rfl) c1 (by decide)
  have site : Binary.Site outputCode d 0x1da :=
    ⟨reset.ready,reset.rip,wide,reset.buf.image.code outputFound⟩
  obtain ⟨e,pe,ee⟩ := at1da site.tracked
  obtain ⟨f,pf,ef⟩ := at1dd pe
  have sf : stackPtr f = stackPtr b := by
    change gpr f 4 = _
    rw [ef,ee,reset.regs]; rfl
  have rf : ToolsShared.Room f := by rw [ToolsShared.Room,sf]; exact rb
  have empty := reset.buf.same pf.mem
  obtain ⟨g,c2⟩ := call1e4 pf.toSite (empty.image.write (.inr (by
    have low := rf.push
    unfold ToolsShared.Room at rf
    omega)))
  obtain ⟨h,out⟩ := Message.oversize.invoke empty rf
    (by rw [ef,ee,reset.regs,eb,ea]; rfl) (by rw [ef]; rfl)
    (by decide) (by decide) c2 (by decide)
  have last : Binary.Site outputCode h 0x1e9 :=
    ⟨out.ready,out.rip,wide,out.buf.image.code outputFound⟩
  obtain ⟨t,pt,et⟩ := at1e9 last.tracked
  have offB : OffGate b := by rw [OffGate,pb.rip]; decide
  have offF : OffGate f := by rw [OffGate,pf.rip]; decide
  have path : ProcessTools.Path OffGate s t := (safe pb.route).join
    (.cons offB c1.trace (((safe reset.path).join (safe pf.route)).join
      (.cons offF c2.trace ((safe out.path).join (safe pt.route)))))
  have argv1 : SameArgv b d := by
    have len : (0x10000c008 : Word).toNat = 0x10000c008 := rfl
    have flag : (0x10000c018 : Word).toNat = 0x10000c018 := rfl
    have low := rb.1
    apply SameArgv.ofChange reset.frame
    unfold resetFootprint Spills resetFields SpanAt
    intros; omega
  have argv2 : SameArgv f h := by
    have base : replyBufferAddr.toNat = 0x10002c200 := rfl
    have len : (0x10000c008 : Word).toNat = 0x10000c008 := rfl
    have low := rf.1
    apply SameArgv.ofChange out.frame
    unfold putFootprint Spills SpanAt
    intros; omega
  have argv : SameArgv s t := by
    intro i mem
    rw [pt.mem,argv2 i mem,pf.mem,argv1 i mem,pb.mem]
  have top (stack : stackPtr s = 0x103feff80) :
      memLoad t.external 0x103feffb8 64 = memLoad s.external 0x103feffb8 64 := by
    have height : (stackPtr b).toNat = 0x103feff80 := by rw [sb,stack]; rfl
    have height' : (stackPtr f).toNat = 0x103feff80 := by rw [sf,height]
    have addr : (0x103feffb8 : Word).toNat = 0x103feffb8 := rfl
    have base : replyBufferAddr.toNat = 0x10002c200 := rfl
    have len : (0x10000c008 : Word).toNat = 0x10000c008 := rfl
    have flag : (0x10000c018 : Word).toNat = 0x10000c018 := rfl
    have saved := reset.frame.load 0x103feffb8 64 (by decide)
      (by unfold resetFootprint Spills resetFields SpanAt; intros; omega)
    have kept := out.frame.load 0x103feffb8 64 (by decide)
      (by unfold putFootprint Spills SpanAt; intros; omega)
    rw [pt.mem,kept,pf.mem,saved,pb.mem]
  have bp : gpr t 5 = gpr s 5 := by
    rw [et,setReg,ite_eq_right (by decide : (5 : Reg) ≠ 0),out.keep 5 (by decide),ef,ee,reset.regs,eb,ea]; rfl
  refine ⟨t,path,⟨pt.toSite,?_,(out.buf.same pt.mem).complete (by decide),?_,?_⟩,
    (out.buf.same pt.mem).descriptor,?_,bp,?_,argv,?_,top⟩
  · rw [headerAddr,bp]; exact m.header
  · rw [dword,et,BitVec.xor_self]; rfl
  · rw [et,setReg,ite_eq_right (by decide : (13 : Reg) ≠ 0),out.keep 13 (by decide),ef,ee,reset.regs,eb,ea]; exact m.cap
  · rw [et,setReg,ite_eq_right (by decide : (4 : Reg) ≠ 0),out.keep 4 (by decide),ef,ee,reset.regs,eb,ea]; rfl
  · rw [et,setReg,ite_eq_right (by decide : (14 : Reg) ≠ 0),out.keep 14 (by decide),ef,ee,reset.regs,eb,ea]; rfl
  · rw [et,setReg,ite_eq_right (by decide : (12 : Reg) ≠ 0),out.keep 12 (by decide),ef,ee,reset.regs,eb,ea]; rfl

end JobChannel.HTTPS.Agent.ProcessResults.Main
