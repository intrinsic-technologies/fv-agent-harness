import Harness.Proofs.ProcessResultsMainReplace

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 4200000

namespace JobChannel.HTTPS.Agent.ProcessResults
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared Harness.Spec.Headline
open _root_.JobChannel.Harness
open ToolsElf (outputCode outputFound utfFound headerAddr)
open ProcessTools (OffGate)

namespace Main
variable {s t : CPU} {xs : Bytes} {ok : Bool}

theorem invalid (bad : InvalidText) (pos : Binary.Site outputCode s 0x1be)
    (buf : PartialReply s xs) (len : 0 < xs.length) (m : MainStack s)
    (no : text xs = false) : ∃ t, Ready s t replacement := by
  obtain ⟨a,pa,ea⟩ := checkFlag pos (buf.image.read (by unfold Area; decide))
  rw [ite_eq_left buf.clear] at pa
  have live := buf.same pa.mem
  obtain ⟨b,pb,bp,cap,sp,flag,args⟩ :=
    bad ⟨pa.ready,pa.rip,wide,live.image.code utfFound⟩ (live.complete len) no
  rw [ea] at bp cap sp flag args
  have d := (live.same pb.mem).descriptor
  obtain ⟨t,out⟩ := fixed ⟨pb.ready,pb.rip,wide,d.image.code outputFound⟩ d (m.move sp bp cap)
  exact ⟨t,out.before ((safe pa.route).join (safe pb.route)) sp bp flag args (pb.mem.trans pa.mem)⟩

theorem finish (h : Assembled s xs) (bad : InvalidText)
    (pos : Binary.Site outputCode s 0x1be) (m : MainStack s)
    (status : (dword s 0 != 0) = ok) : ∃ t, Ready s t (ResultIO.finish ok xs) := by
  cases h with
  | fit buf len =>
    cases valid : text xs with
    | true =>
      have good : xs.length ≤ resultMax ∧ text xs = true := ⟨buf.bound,valid⟩
      rw [ResultIO.finish,ite_eq_left good]
      obtain ⟨a,t,left,right,ready,keep,flag⟩ :=
        validate (f := ⟨if ok then 0x80 else 0x81,xs⟩) pos buf len valid
          (by rw [status]; rfl) m.cap m.header
      exact ⟨t,(safe left).join (safe right),ready,(buf.same keep.mem).descriptor,
        keep.sp,keep.bp,flag,.same keep.mem,keep.args,fun _ => by rw [keep.mem]⟩
    | false =>
      have no : ¬ (xs.length ≤ resultMax ∧ text xs = true) := by simp [valid]
      rw [ResultIO.finish,ite_eq_right no]
      exact invalid bad pos buf len m valid
  | overflow d flag over =>
    have no : ¬ (xs.length ≤ resultMax ∧ text xs = true) := fun q => Nat.not_le.mpr over q.1
    rw [ResultIO.finish,ite_eq_right no]
    obtain ⟨a,pa,ea⟩ := checkFlag pos (d.image.read (by unfold Area; decide))
    rw [ite_eq_right flag] at pa
    have live : Descriptor a :=
      ⟨by rw [pa.mem]; exact d.image,by rw [pa.mem]; exact d.ptr,by rw [pa.mem]; exact d.cap⟩
    obtain ⟨t,out⟩ := fixed pa.toSite live (m.move (by rw [ea]) (by rw [ea]) (by rw [ea]))
    exact ⟨t,out.before (safe pa.route) (by rw [ea]) (by rw [ea]) (by rw [ea]) (by rw [ea]) pa.mem⟩

end Main

theorem guardedHeader (bad : InvalidText) : GuardedHeader := by
  intro main origin s result out caller start frame argSlot
  have saved := caller.move out.toSavedSlots
  have stack : InvokeStack s := ⟨out.buf.descriptor.image,out.site,saved.space,saved.ret⟩
  obtain ⟨a,ret⟩ := stack.finish
  have sp : stackPtr a = stackPtr main := ret.sp.trans saved.sp
  have bp := ret.bp.trans saved.bp
  have cap := ret.r13.trans saved.cap
  have flag := (ret.r14.trans saved.flag).trans saved.stop
  have args : gpr a 12 = gpr main 12 := by
    have slot := out.slots 0xa0 (by decide) (by decide)
    refine ret.r12.trans (slot.trans ?_)
    rw [start]
    exact argSlot
  have mainSP : stackPtr main = 0x103feff80 := by rw [← caller.sp,start]; rfl
  have startSlot : memLoad a.external 0x103feffb8 64 = memLoad origin.external 0x103feffb8 64 := by
    have slot := out.slots 0x108 (by decide) (by decide)
    rw [out.sp,start] at slot
    rw [ret.mem]
    exact slot
  have top := saved.stack.move sp bp cap
  have ok : (dword a 0 != 0) = result.1 := by
    rw [dword,ret.result,ToolsArgs.narrow32]
    exact out.success
  obtain ⟨b,ready⟩ := Main.finish (out.buf.same ret.mem) bad ret.site top ok
  obtain ⟨t,path,trap,delta,sp',flag',addr,args'⟩ := ready.valid.encode
  have lo := ready.valid.stack.1
  have keep : Descriptor t := ready.descriptor.move delta (by
    intro i hit
    have := hit.1
    omega)
  have argv : SameArgv b t := by
    apply SameArgv.ofChange delta
    unfold SpanAt
    intros; omega
  have savedPC : memLoad t.external 0x103feffb8 64 = memLoad origin.external 0x103feffb8 64 := by
    have loc : (headerAddr b).toNat = 0x103feff83 := by
      rw [headerAddr,ready.bp,bp,frame]; rfl
    have retAddr : (0x103feffb8 : Word).toNat = 0x103feffb8 := rfl
    have keepPC := delta.load 0x103feffb8 64 (by decide)
      (by unfold SpanAt; intros; omega)
    exact keepPC.trans ((ready.top (sp.trans mainSP)).trans startSlot)
  have base := congrArg (fun x => x - (-0x2d#64)) addr
  simp only [headerAddr,BitVec.add_sub_cancel] at base
  have argv0 : SameArgv origin a := out.template.trans (.same ret.mem)
  refine ⟨t,((Main.safe ret.trace).join ready.path).join (Main.safe path),trap,keep,
    ?_,base.trans (ready.bp.trans bp),flag'.trans (ready.flag.trans flag),
    (argv0.trans ready.argv).trans argv,savedPC,
    args'.trans (ready.args.trans args),trap.issue.limit⟩
  exact (sp'.trans ready.sp).trans sp

end JobChannel.HTTPS.Agent.ProcessResults
