import Harness.Proofs.ProcessResultsReadEnd

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 3200000

namespace JobChannel.HTTPS.Agent.ProcessResults.ReadFile
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared Harness.Spec.Headline
open _root_.JobChannel.Harness
open ToolsEffects (body1d87 body1d87Found)
open ToolsElf (readEntryCode readEntryFound)
open ResultIO (FileCall ReadLoop readLimit formatted)
open Harness.Proofs.ProcessResults (RegularRead)

variable {s t : CPU} {a : Tools.Action} {xs : Bytes} {f : Frame} {live : Live}
variable {r : KernelRun} {k n i j : Nat} {first e : ResultIO.Event} {es : List ResultIO.Event}

structure Opened (r : KernelRun) (k i : Nat) (f : Frame) (a : Tools.Action)
    (first : ResultIO.Event) : Prop where
  accepted : ToolIO.Accepted r k first.issue i f a
  file : FileCall r k first (.openFile 2 (Workspace.work a.first) {} 0)
  fd : (r.state first.resume).cpu.GPR[0] = 2

structure Service (r : KernelRun) (k n : Nat) : Prop where
  opening : ∀ {i f a s t} {e : ResultIO.Event}, ToolIO.Accepted r k e.issue i f a → a.tool = .readFile →
    Resume r k n e s t 0x1d9a → Path a s →
    gpr s 0 = 4 → gpr s 7 = 0x10002c0d0 → gpr s 6 = 0 → gpr s 2 = 0 →
    FileCall r k e (.openFile 2 (Workspace.work a.first) {} 0) ∧
      (0 ≤ e.code r → (r.state e.resume).cpu.GPR[0] = 2)
  reading : ∀ {i f a first es s t} {e : ResultIO.Event},
    Opened r k i f a first → a.tool = .readFile →
    Past r k e.issue i f (first :: es) → (∀ d ∈ es, d.nr r = 0) →
    ToolIO.Accepted r k e.issue i f a → Resume r k n e s t 0x1e07 →
    gpr s 0 = 0 → gpr s 7 = 2 → gpr s 2 = 8192 →
    FileCall r k e (.read 2 8192) ∧ (0 ≤ e.code r → RegularRead r k n e)
  closing : ∀ {i f a first es s t pc} {e : ResultIO.Event},
    Opened r k i f a first → a.tool = .readFile →
    Past r k e.issue i f (first :: es) → (∀ d ∈ es, d.nr r = 0) →
    ToolIO.Accepted r k e.issue i f a → Resume r k n e s t pc →
    gpr s 0 = 5 → gpr s 7 = 2 → FileCall r k e (.close 2)

theorem loop (h : Session r k n i f a live) (tool : a.tool = .readFile)
    (svc : Service r k n) (physical : ToolIO.PhysicalReads r k n)
    (origins : ToolIO.ReadOrigins r k n) (errors : Errors)
    (opened : Opened r k i f a first) (fuel : Nat)
    (start : live (first :: es) j s) (reads : ∀ d ∈ es, d.nr r = 0)
    (ctx : Path a s) (req : ReadRequest s xs) (remaining : readLimit < xs.length + fuel) :
    ∃ middle last l t o, j ≤ l ∧ live (first :: ((es ++ middle) ++ [last])) l t ∧
      ReadLoop r k xs middle o ∧ FileCall r k last (.close 2) ∧ Output s t (formatted a o) := by
  induction fuel generalizing s j xs es with
  | zero =>
    have := req.limit
    omega
  | succ fuel ih =>
    obtain ⟨e,u,left,issued,ret,back⟩ := h.resume start (readRequest req)
    obtain ⟨file,regular⟩ := svc.reading opened tool (h.past issued) reads (h.accepted issued)
      ret req.nr req.fd req.len
    obtain ⟨input,fd,save,ctx'⟩ := readReturned req ctx ret
    obtain ⟨v,route,keep,_,frame,next⟩ :=
      input.cycle fd ctx'.space file regular physical origins
    obtain ⟨m,le,here⟩ := h.route back route
    have prior : ∀ d ∈ es ++ [e], d.nr r = 0 := by
      intro d mem
      rcases List.mem_append.mp mem with old | new
      · exact reads d old
      · obtain rfl := List.mem_singleton.mp new
        exact file.1.1
    have raised := ret.next.order
    have path := ctx'.put keep.sp frame
    have earlier := save.trans keep
    cases next with
    | @again bs call data positive request =>
      have size := List.length_pos_iff.mpr positive
      have fits := request.limit
      rw [List.length_append] at fits
      obtain ⟨tail,last,l,t,o,order,now,history,closed,result⟩ :=
        ih (xs := xs ++ bs) (s := v) (j := m) (es := es ++ [e]) here prior path request (by rw [List.length_append]; omega)
      refine ⟨e :: tail,last,l,t,o,by omega,?_,.more call data positive fits history,closed,
        result.earlier earlier⟩
      simpa only [List.append_assoc,List.singleton_append] using now
    | @close o history nr fd ending =>
      obtain ⟨pc,close⟩ := closing ending path nr errors
      obtain ⟨last,w,order,atClose,res,done⟩ := h.resume here close.trap
      have closed := svc.closing opened tool (es := es ++ [e]) (h.past atClose) prior
        (h.accepted atClose) res nr fd
      obtain ⟨t,route',out⟩ := close.finish res
      obtain ⟨l,stop,now⟩ := h.route done route'
      have later := res.next.order
      exact ⟨[e],last,l,t,o,by omega,now,history,closed,out.earlier earlier⟩

theorem command (svc : Service r k n) (physical : ToolIO.PhysicalReads r k n)
    (origins : ToolIO.ReadOrigins r k n) (errors : Errors) : Command r k n .readFile := by
  intro i f a live j s h tool start entry
  have pos : Binary.Site readEntryCode s 0x1d87 := by
    refine ⟨entry.ready,?_,wide,entry.buf.image.code readEntryFound⟩
    rw [entry.ip,tool]; rfl
  obtain ⟨p,stepped,nr,path,flags,mode,zero,sp,_⟩ := readOpen pos
  obtain ⟨m,le,atOpen⟩ := h.route start (.ofLocal stepped.route)
  have ctx := (Path.ofPrepared (s := s) entry.prepared entry.first entry.low entry.space).same
    (t := p) sp stepped.mem
  have prior := entry.buf.same stepped.mem
  have request : Request p 0x1d9a := by
    refine ⟨stepped.ready,prior.image,stepped.rip,by decide,by rw [nr]; decide,?_,?_⟩
    · rw [nr]
      intro bad
      exact False.elim ((by decide : ¬ ((4 : Word) = 0 ∨ (4 : Word) = 1)) bad)
    · intro addr hit
      unfold destinations at hit
      rw [nr] at hit
      exact False.elim hit
  obtain ⟨e,u,order,issued,ret,back⟩ := h.resume atOpen request
  have accepted := h.accepted issued
  obtain ⟨file,fd⟩ := svc.opening accepted tool ret ctx nr path flags mode
  obtain ⟨save,ctx',frame⟩ := quietReturn ctx ret (.inl nr)
  have earlier := (SavedSlots.same (s := s) (t := p) sp stepped.mem).trans save
  have empty := prior.move (t := u) frame (by simp)
  have after : Binary.Site body1d87 u 0x1d9c := ⟨ret.ready,ret.ip,wide,empty.image.code body1d87Found⟩
  have time := ret.next.order
  by_cases err : e.code r < 0
  · have denied : (gpr u 0).toInt < 0 := ret.result.symm ▸ err
    obtain ⟨t,route,result⟩ := errors.denied ctx' after empty
      ((ret.kept 15 (by decide) (by decide) (by decide) (by decide)).trans zero) denied
    obtain ⟨l,stop,now⟩ := h.route back route
    rw [ret.result] at result
    refine ⟨[e],l,t,.failed .openFile (e.code r),by omega,now,?_,result.earlier earlier⟩
    simp only [ResultIO.Invoke,tool]
    exact ⟨e,file,.inl ⟨err,rfl,rfl⟩⟩
  · have two := fd (by omega)
    have reg : gpr u 0 = 2 := by rw [ret.after.regs] at two; exact two
    obtain ⟨v,steps,num,desc,addr,len,total,source,saved,_,stack⟩ :=
      firstRead after (by rw [reg]; rfl)
    have req : ReadRequest v [] :=
      ⟨steps.toSite,empty.same steps.mem,by decide,num,desc.trans reg,addr,len,total,
        source,saved.trans reg⟩
    obtain ⟨b,go,now⟩ := h.route back (.ofLocal steps.route)
    have opened : Opened r k i f a e := ⟨accepted,file,two⟩
    obtain ⟨middle,last,l,t,o,bound,endLive,history,closed,result⟩ :=
      loop h tool svc physical origins errors opened (readLimit+1) (es := []) now
        (by simp) (ctx'.same stack steps.mem) req (by simp)
    refine ⟨e :: (middle ++ [last]),l,t,o,by omega,endLive,?_,
      result.earlier (earlier.trans (.same stack steps.mem))⟩
    simp only [ResultIO.Invoke,tool]
    exact ⟨e,file,.inr ⟨by rw [ResultIO.Event.code,two]; rfl,middle,last,rfl,history,closed⟩⟩

end JobChannel.HTTPS.Agent.ProcessResults.ReadFile
