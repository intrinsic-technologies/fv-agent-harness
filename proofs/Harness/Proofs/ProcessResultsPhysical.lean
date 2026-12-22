import Harness.Proofs.ProcessResultsAtHeader
import Harness.Proofs.ProcessResultsMain
import Harness.Proofs.ProcessResultsPrologue
import Harness.Proofs.ProcessResultsSend
import Harness.Proofs.ProcessResultsDispatchTrace
import Harness.Proofs.ProcessResultsDispatchReturn
import Harness.Proofs.ProcessToolsMainSaved
import Harness.Proofs.ProcessToolsMainReadVisit
import Harness.Proofs.ProcessToolsResume
import Harness.Proofs.ProcessToolsSetup
import Harness.Proofs.ProcessToolsFrames
import Harness.Proofs.ProcessToolHandles
import Harness.Proofs.ProcessWorkOpenSpec
import Kernel.Proofs.ProcessFilesWriteRetry
import Harness.Proofs.ProcessPinned

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 32768
set_option maxHeartbeats 3500000

namespace JobChannel.HTTPS.Agent.ProcessResults
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared Harness.Spec.Headline Harness.Spec.Runtime
open _root_.JobChannel.Harness
open Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.ProcessView (Call Next Attribution)
open Kernel.Proofs.Direct (pin pin_eq_pinned)
open ResultIO (Grounded reply)

namespace Publication

variable {r : KernelRun} {ed : Controller.Edition} {k n target : Nat} {who : Attribution}

private theorem booted : Booted pin r.world r.env r.initial := by
  rw [pin_eq_pinned]; exact r.boot

private theorem priorChannels (channels : ProcessTools.Main.Channels r k (k+n))
    {j : Nat} (hi : j < k+n) : ProcessTools.Main.Channels r k j :=
  fun h lo lt call => channels h lo (Nat.lt_trans lt hi) call

private theorem outputEndpoint (first : FirstUser r.state k) (v : Visits r k n target who)
    (channels : ProcessTools.Main.Channels r k (k+n)) {j : Nat} (_lo : k ≤ j) (hi : j < k+n)
    (call : Call large r.state 1 j) (sel : (r.state j).cpu.GPR[7] = 1) :
    ProcessView.Endpoint r.state 1 j resultPipe true :=
  (priorChannels channels hi).result v.kernel first v.cov v.pv (Nat.le_of_lt hi) call sel

private theorem inputEndpoint (first : FirstUser r.state k) (v : Visits r k n target who)
    (channels : ProcessTools.Main.Channels r k (k+n)) {j : Nat} (hi : j < k+n)
    (call : Call large r.state 1 j) (sel : (r.state j).cpu.GPR[7] = 0) :
    ProcessView.Endpoint r.state 1 j commandPipe false :=
  (priorChannels channels hi).command v.kernel first v.cov v.pv (Nat.le_of_lt hi) call sel

private theorem toRoute {s t : CPU} {g : CPU → Prop} (p : ProcessTools.Path g s t) :
    Route s t := by
  induction p with
  | nil => exact .nil _
  | cons _ op _ ih => exact .cons op ih

private theorem stopped (v : Visits r k n target who)
    {s t : CPU} {i j : Nat} {f : Frame} {es : List ResultIO.Event} {bytes : Bytes}
    (main : ProcessTools.Main.Registers s) (fail : Stop s t)
    (a : Before r k target i f bytes es j t) : False := by
  obtain ⟨u,back,flag,sp,mem⟩ := fail
  have image : Loaded u.external := by rw [mem]; exact main.loaded
  have site : Binary.Site ToolsElf.preludeCode u 0x55 :=
    ⟨back.ready,back.rip,wide,image.code ToolsElf.preludeFound⟩
  obtain ⟨z,path,exit⟩ := ProcessTools.Main.exit55 site flag image (sp.trans main.sp)
    (by rw [mem]; exact main.ret)
  obtain ⟨l,_,visit⟩ := a.route v ((Route.ofLocal back.route).join (toRoute path))
  obtain ⟨m,_,state,call⟩ := visit.trap v (pc := 0x1b) (by decide) exit.loaded exit.site.rip
  rcases exit.issue v.kernel v.cov v.pv state.past.lo (state.high v) state.active with
    ⟨miss,_⟩ | ⟨_,nr25,terminal⟩
  · exact miss call
  have lt : m < target := by
    refine Nat.lt_of_le_of_ne state.le ?_
    intro eq
    rw [eq] at nr25
    have op := v.goal.operation
    omega
  exact terminal target lt (Nat.le_of_lt v.goal.hi) v.goal.user

private theorem nextVisit (first : FirstUser r.state k) (v : Visits r k n target who)
    {j h : Nat} (lo : k ≤ j) (hi : h ≤ k+n)
    (active : ProcessView.User r.state j 1) (later : ProcessView.User r.state h 1) (lt : j < h) :
    ∃ l, l ≤ h ∧ Next r.state 1 j l := by
  have step := ProcessTools.visit_induction v.kernel v.cov first
    (fun q => j < q → ∃ l, l ≤ q ∧ Next r.state 1 j l)
    (fun _ _ _ initial early => False.elim (initial.2 j early active))
    (by
      intro t u _ _ successor ih ju
      rcases Nat.lt_trichotomy j t with before | eq | after
      · obtain ⟨l,le,next⟩ := ih before
        exact ⟨l,Nat.le_trans le (Nat.le_of_lt successor.order),next⟩
      · subst t
        exact ⟨u,Nat.le_refl _,successor⟩
      · exact False.elim (successor.away j after ju active))
  exact step h (Nat.le_trans lo (Nat.le_of_lt lt)) hi later lt

private theorem reachPrior (first : FirstUser r.state k) (v : Visits r k n target who)
    {h pc : Nat} {s : CPU} (stop : Call large r.state 1 h) (high : h < k+n)
    (listed : pc ∈ ProcessTools.syscallSites) (mem : Loaded s.external) (ip : s.RIP = pcAt pc) :
    ∀ fuel j x, k ≤ j → j ≤ h → h < j+fuel → ProcessTools.Active r j 1 x → Route x s →
      ∃ l, j ≤ l ∧ l ≤ h ∧ ProcessTools.Active r l 1 s ∧ Call large r.state 1 l ∧
        Pipes.taken r k (l-k) .command = Pipes.taken r k (j-k) .command ∧
        Pipes.sent r k (l-k) .result = Pipes.sent r k (j-k) .result ∧
        (∀ q, j ≤ q → q < l → ¬ Call large r.state 1 q) := by
  intro fuel
  induction fuel with
  | zero => intro j x lo le bound; omega
  | succ fuel ih =>
    intro j x lo le bound active path
    have hi := Nat.lt_of_le_of_lt le high
    have step : (x = s ∧ Call large r.state 1 j) ∨
        (¬ Call large r.state 1 j ∧ ∀ l ≤ k+n, Next r.state 1 j l →
          ∃ y, ProcessTools.Active r l 1 y ∧ Route y s) := by
      cases path with
      | nil =>
        rcases active.issue v.kernel v.cov v.pv lo hi mem listed ip with ⟨no,retry⟩ | issue
        · exact .inr ⟨no,fun l hl edge => ⟨_,retry l hl edge,.nil _⟩⟩
        · exact .inl ⟨rfl,issue.call⟩
      | cons op tail =>
        obtain ⟨no,go⟩ := v.motion j lo hi _ _ active op
        refine .inr ⟨no,?_⟩
        intro l hl edge
        rcases go l hl edge with retry | after
        · exact ⟨_,retry,.cons op tail⟩
        · exact ⟨_,after,tail⟩
    rcases step with ⟨atSite,call⟩ | ⟨no,go⟩
    · subst x
      exact ⟨j,Nat.le_refl _,le,active,call,rfl,rfl,fun _ jq qj => False.elim (Nat.not_lt_of_ge jq qj)⟩
    have strict := Nat.lt_of_le_of_ne le (fun eq => no (eq.symm ▸ stop))
    obtain ⟨m,mh,edge⟩ :=
      nextVisit first v lo (Nat.le_of_lt high) active.user ⟨stop.1,stop.2.1⟩ strict
    have jm := edge.order
    have top := Nat.le_trans mh (Nat.le_of_lt high)
    obtain ⟨y,now,route⟩ := go m top edge
    obtain ⟨input,output⟩ := (Quiet.noCall no).streams v.kernel v.cov v.history edge top
    obtain ⟨l,ml,lh,last,issue,taken,sent,none⟩ := ih m y (by omega) mh (by omega) now route
    refine ⟨l,by omega,lh,last,issue,taken.trans input,sent.trans output,?_⟩
    intro q jq ql called
    by_cases mq : m ≤ q
    · exact none q mq ql called
    by_cases start : j = q
    · subst q; exact no called
    exact edge.away q (by omega) (by omega) ⟨called.1,called.2.1⟩

private theorem reach (first : FirstUser r.state k) (v : Visits r k n target who)
    {h pc : Nat} {s : CPU} (stop : Call large r.state 1 h) (high : h < k+n)
    (listed : pc ∈ ProcessTools.syscallSites) (mem : Loaded s.external) (ip : s.RIP = pcAt pc) :
    ∀ fuel j x, k ≤ j → j ≤ h → h < j+fuel → ProcessTools.Active r j 1 x → Route x s →
      ∃ l, j ≤ l ∧ l ≤ h ∧ ProcessTools.Active r l 1 s ∧ Call large r.state 1 l ∧
        Pipes.taken r k (l-k) .command = Pipes.taken r k (j-k) .command ∧
        Pipes.sent r k (l-k) .result = Pipes.sent r k (j-k) .result := by
  intro fuel j x lo le bound active path
  obtain ⟨l,jl,lh,here,issued,input,output,_⟩ :=
    reachPrior first v stop high listed mem ip fuel j x lo le bound active path
  exact ⟨l,jl,lh,here,issued,input,output⟩

private theorem readBack (first : FirstUser r.state k) (v : Visits r k n target who)
    (channels : ProcessTools.Main.Channels r k (k+n))
    {j l pc count : Nat} {addr : Word} {s : CPU} (lo : k ≤ j) (hi : l ≤ k+n)
    (a : ProcessTools.Active r j 1 s) (regs : ProcessTools.Main.Registers s)
    (call : Call large r.state 1 j) (next : Next r.state 1 j l)
    (site : pc ∈ ProcessTools.syscallSites) (ip : s.RIP = pcAt pc)
    (req : ToolsElf.Issued s 0 addr count) (area : Area addr (min count 4096))
    (low : 0x10000b670 ≤ addr.toNat) :
    ProcessTools.Main.ReadBack r k j l s (ProcessTools.guest r l) addr count ∧
    Pipes.sent r k (l-k) .result = Pipes.sent r k (j-k) .result := by
  have bound := Nat.lt_of_lt_of_le next.order hi
  have fd : (r.state j).cpu.GPR[7] = 0 := (a.equal.regs.gpr 7).symm.trans req.fd
  have op : ProcessView.nr r.state j = 0 := by rw [ProcessView.nr,a.toSample.rax,req.number]; rfl
  have ep := inputEndpoint first v channels bound call fd
  rcases a.issue v.kernel v.cov v.pv lo bound regs.loaded site ip with ⟨miss,_⟩ | issue
  · exact (miss call).elim
  exact ⟨ProcessTools.Main.receive v.kernel v.cov v.pv lo hi next a issue ep req area low,
    sent_same v.kernel v.cov v.history next.start next.away (Nat.le_of_lt next.order) hi
      (fun _ _ test => by omega)⟩

private theorem noInput (first : FirstUser r.state k) (v : Visits r k n target who)
    (channels : ProcessTools.Main.Channels r k (k+n))
    {j l : Nat} {s : CPU} (lo : k ≤ j) (hi : l ≤ k+n)
    (a : ProcessTools.Active r j 1 s) (head : ProcessTools.Main.HeaderTrap s 0)
    (call : Call large r.state 1 j) (next : Next r.state 1 j l)
    (size : (Pipes.taken r k (l-k) .command).length ≤ (Pipes.taken r k (j-k) .command).length) :
    ∃ t u, ProcessTools.Active r l 1 t ∧ Route t u ∧ ProcessTools.Main.ExitTrap u := by
  obtain ⟨back,_⟩ := readBack first v channels lo hi a head.toRegisters call next (pc := 0xa8)
    (by decide) head.site.rip head.call (by unfold Area; decide) (by decide)
  rcases back.outcome with ⟨err,_⟩ | ⟨xs,pos,_,_,_,more⟩
  · have loaded := back.change.live head.loaded
    have site : Binary.Site ToolsElf.preludeCode (ProcessTools.guest r l) 0xaa :=
      ⟨back.active.ready,by rw [back.ip,head.site.rip]; rfl,wide,
        loaded.code ToolsElf.preludeFound⟩
    have ret := head.ret.keep back.change (by
      intro i low high
      change ¬ (0x103feff83 ≤ i ∧ i < 0x103feff83 + 5)
      omega)
    obtain ⟨u,path,exit⟩ := ProcessTools.Main.headerStop site err
      ((back.regs 14 (by decide)).trans head.flag) loaded
      ((back.regs 4 (by decide)).trans head.sp) ret
    exact ⟨_,u,back.active,toRoute path,exit⟩
  · rw [more,List.length_append] at size
    omega

private theorem laterCalls (first : FirstUser r.state k) (v : Visits r k n target who)
    (channels : ProcessTools.Main.Channels r k (k+n))
    {j : Nat} {s main : CPU} {rows : List (Frame × ResultIO.Observation)}
    {f : Frame} {o : ResultIO.Observation} (wr : AtWrite r k target rows f o main j s)
    (reg : ProcessTools.Main.Registers s) : ResultIO.AfterHeader r k n j rows.length f := by
  intro h jh high current entered
  have last : Call large r.state 1 h := entered
  have visitor : ProcessView.User r.state h 1 := ⟨last.1,last.2.1⟩
  let allowed :=
    ((r.state h).cpu.GPR[0] = 1 ∧ (r.state h).cpu.GPR[7] = 1) ∨
    ((r.state h).cpu.GPR[0] = 0 ∧ (r.state h).cpu.GPR[7] = 0) ∨
    (r.state h).cpu.GPR[0] = 25
  change allowed
  obtain ⟨es,a,_⟩ := wr.observed
  have lo := a.past.lo
  have finishExit {l : Nat} {x y : CPU} (jl : j ≤ l) (lh : l ≤ h)
      (active : ProcessTools.Active r l 1 x) (route : Route x y)
      (exit : ProcessTools.Main.ExitTrap y) : allowed := by
    obtain ⟨m,lm,mh,b,call,_⟩ := reach first v last high (pc := 0x1b) (by decide)
      exit.loaded exit.site.rip (h+1) l x (by omega) lh (by omega) active route
    rcases exit.issue v.kernel v.cov v.pv (by omega) (by omega) b with
      ⟨miss,_⟩ | ⟨_,_,terminal⟩
    · exact (miss call).elim
    have eq : m = h := Nat.le_antisymm mh (Nat.le_of_not_gt
      (fun lt => terminal h lt (Nat.le_of_lt high) visitor))
    subst m
    exact .inr (.inr (b.toSample.rax.trans exit.nr))
  have failed {l : Nat} {x y : CPU} (jl : j ≤ l) (lh : l ≤ h)
      (now : ProcessTools.Active r l 1 y) (saved : ProcessTools.Main.Registers x)
      (failure : Stop x y) : allowed := by
    obtain ⟨u,back,flag,sp,mem⟩ := failure
    have live : Loaded u.external := by rw [mem]; exact saved.loaded
    obtain ⟨t,path,exit⟩ := ProcessTools.Main.exit55
      (s := u) ⟨back.ready,back.rip,wide,live.code ToolsElf.preludeFound⟩
      flag live (sp.trans saved.sp) (by rw [mem]; exact saved.ret)
    exact finishExit jl lh now ((Route.ofLocal back.route).join (toRoute path)) exit
  have atInput {l : Nat} {x y : CPU} (jl : j ≤ l) (lh : l ≤ h)
      (now : ProcessTools.Active r l 1 x) (path : Route x y)
      (head : ProcessTools.Main.HeaderTrap y 0) : allowed := by
    obtain ⟨m,lm,mh,b,call,_⟩ := reach first v last high (pc := 0xa8) (by decide)
      head.loaded head.site.rip (h+1) l x (by omega) lh (by omega) now path
    by_cases eq : m = h
    · subst m
      exact .inr (.inl ⟨b.toSample.rax.trans head.call.number,
        (b.equal.regs.gpr 7).symm.trans head.call.fd⟩)
    obtain ⟨q,qh,next⟩ := nextVisit first v (by omega) (Nat.le_of_lt high) b.user visitor
      (Nat.lt_of_le_of_ne mh eq)
    have left := (Pipes.longer (show j-k ≤ m-k by omega) r k .command).2.length_le
    have right := (Pipes.longer (show q-k ≤ h-k by omega) r k .command).2.length_le
    rw [same_command a.past.current current (Nat.le_of_lt jh)] at left
    have mq := next.order
    obtain ⟨z,u,resumed,tail,exit⟩ :=
      noInput first v channels (by omega) (by omega) b head call next (Nat.le_trans right left)
    exact finishExit (by omega) qh resumed tail exit
  have chunks : ∀ fuel l x y off, j ≤ l → l ≤ h → h < l+fuel →
      ProcessTools.Active r l 1 x → Route x y → ProcessTools.Main.Registers y →
      Payload y (reply f o).body off → allowed := by
    intro fuel
    induction fuel with
    | zero => intro l x y off jl lh bound; omega
    | succ fuel ih =>
      intro l x y off jl lh bound now path saved p
      obtain ⟨m,lm,mh,b,call,_⟩ := reach first v last high (pc := 0x2c4) (by decide)
        saved.loaded p.req.site.rip (h+1) l x (by omega) lh (by omega) now path
      have fd := (b.equal.regs.gpr 7).symm.trans p.req.call.fd
      by_cases eq : m = h
      · subst m
        exact .inl ⟨b.toSample.rax.trans p.req.call.number,fd⟩
      obtain ⟨q,qh,next⟩ := nextVisit first v (by omega) (Nat.le_of_lt high) b.user visitor
        (Nat.lt_of_le_of_ne mh eq)
      have mq := next.order
      have ep := outputEndpoint first v channels (by omega) (by omega) call fd
      obtain ⟨z,live,out⟩ := p.returned v.kernel v.cov v.pv (by omega) (by omega) next b call ep
      rcases out with fail | ⟨_,_,u,move,kept,step⟩
      · exact failed (by omega) qh live saved fail
      have regs : ProcessTools.Main.Registers u :=
        saved.same kept.mem kept.sp kept.bp kept.cap kept.args
      rcases step with ⟨_,done⟩ | more
      · obtain ⟨w,t,left,right,zero,keep⟩ := restart done regs.loaded
        have mainReg : ProcessTools.Main.Registers t :=
          regs.same keep.mem keep.sp keep.bp keep.cap keep.args
        obtain ⟨d,read,_,head⟩ := ProcessTools.Main.header (n := 0) right.toSite
          mainReg zero (by decide)
        exact atInput (by omega) qh live
          ((((Route.ofLocal move).append left.route).append right.route).join (toRoute read)) head
      · exact ih q z u _ (by omega) qh (by omega) live (.ofLocal move) regs more
  obtain ⟨l,lh,next⟩ := nextVisit first v lo (Nat.le_of_lt high) a.active.user visitor jh
  have fd := (a.active.equal.regs.gpr 7).symm.trans wr.header.issue.call.fd
  have ep := outputEndpoint first v channels lo (by omega) wr.call fd
  obtain ⟨t,now,out⟩ := wr.header.returned v.kernel v.cov v.pv lo (by omega) next
    a.active wr.call ep wr.flag
  have jl := Nat.le_of_lt next.order
  rcases out with fail | ⟨_,_,u,path,p,kept⟩
  · exact failed jl lh now reg fail
  · exact chunks (h+1) l t u 0 jl lh (by omega) now (.ofLocal path)
      (reg.same kept.mem kept.sp kept.bp kept.cap kept.args) p

private theorem invoke (v : Visits r k n target who) (bad : InvalidText)
    (commands : Commands r k n)
    {rows : List (Frame × ResultIO.Observation)} {f : Frame} {main : CPU} {j : Nat}
    (h : Before r k target rows.length f (answers reply rows) [] j main)
    (frames : rows.map Prod.fst ++ [f] = ToolIO.frames r k (j-k))
    (reg : ProcessTools.Main.Registers main) (start : BeforeInvoke main f) :
    ∃ l s o, j ≤ l ∧ AtWrite r k target rows f o main l s ∧
      ProcessTools.Main.Registers s := by
  obtain ⟨origin,inv⟩ := prologue start
  have height : (stackPtr origin).toNat = 0x103fefeb0 := by rw [inv.sp]; rfl
  have saved : (0x103feff48 : Word).toNat = 0x103feff48 := rfl
  have ret := reg.ret.keep inv.changed (by
    unfold SpanAt
    rw [saved]
    intros; omega)
  have argv := reg.argv.kept inv.changed (by
    unfold SpanAt
    rw [saved]
    intros; omega)
  obtain ⟨p,jp,a⟩ := h.route v (toRoute inv.path)
  obtain ⟨x,parser,choice⟩ := inv.setup.choice
  obtain ⟨q,pq,b⟩ := a.route v (toRoute parser)
  have slots := SavedSlots.ofChange inv.caller.space choice.sp choice.memory (by
    rw [height]
    unfold ProcessTools.ParserArea
    intros; omega)
  have buf : PartialReply x [] := inv.buf.emptyMove choice.memory (by
    rw [height]
    unfold ProcessTools.ParserArea
    intros; omega)
  have processed :
      ∃ m t es o, q ≤ m ∧ Before r k target rows.length f (answers reply rows) es m t ∧
        Answer r k m rows.length f es o ∧ Output origin t (rawReply f o) := by
    cases parsed : Tools.prepare f with
    | none =>
      have ip := choice.ip
      rw [parsed] at ip
      have site : Binary.Site ToolsElf.dispatchCode x 0x199b :=
        ⟨choice.ready,ip,wide,buf.image.code ToolsElf.dispatchFound⟩
      have room : ToolsShared.Room x := by
        rw [ToolsShared.Room,choice.sp,inv.sp]
        decide
      obtain ⟨t,path,out⟩ := rejectMessage site buf room
      obtain ⟨m,qm,endState⟩ := b.route v (toRoute path)
      refine ⟨m,t,[],.rejected,qm,endState,rejected_answer parsed,?_⟩
      rw [rawReply,parsed]
      exact (out.output (slots.room inv.caller.space) (by decide)).earlier slots
    | some action =>
      obtain ⟨site,tag⟩ := choice.input parsed
      obtain ⟨u,cursor,regs,_⟩ := selectToolTraced action.tool site tag
      have dest := choice.target parsed cursor regs
      obtain ⟨l,ql,c⟩ := b.route v (.ofLocal cursor.route)
      have strict : q < l := by
        refine Nat.lt_of_le_of_ne ql ?_
        intro eq
        have atQ := b.active.toSample.ip.trans site.rip
        have atL := c.active.toSample.ip.trans cursor.rip
        rw [eq] at atQ
        exact dest.off.2 (cursor.rip.trans (atL.symm.trans atQ))
      have accepted : ToolIO.Accepted r k l rows.length f action :=
        ⟨c.past.current,parsed,Tools.prepare_safe parsed,q,b.past.lo,strict,
          ⟨b.active.user,b.active.toSample.ip.trans site.rip⟩,b.past.current⟩
      have kept : SavedSlots origin u :=
        slots.trans (.same (dest.sp.trans choice.sp.symm) cursor.mem)
      have low : 0x103ef0408 ≤ (stackPtr u).toNat := by rw [dest.sp,inv.sp]; decide
      have bp : gpr u 5 = stackPtr u + 0xc0 := by
        rw [dest.bp,inv.bp,dest.sp,inv.sp]
        rfl
      have entry := Entry.ofVerdict dest.verdict parsed cursor.ready cursor.rip
        (buf.same cursor.mem) low (kept.room inv.caller.space) bp
      have session := v.session rows.length f action (answers reply rows)
      obtain ⟨es,m,t,o,lm,endState,actions,out⟩ :=
        commands.get action.tool session rfl (j := l) ⟨c,accepted⟩ entry
      refine ⟨m,t,es,o,Nat.le_trans ql lm,endState.1,?_,?_⟩
      · rw [Answer,parsed]
        exact ⟨endState.2,actions⟩
      · rw [rawReply,parsed]
        exact out.earlier kept
  obtain ⟨m,t,es,o,qm,c,answer,out⟩ := processed
  obtain ⟨y,path,trap,desc,sp,bp,flag,template,retained,base,cap⟩ :=
    guardedHeader bad out inv.caller inv.sp start.bp inv.args
  rw [← reply_eq] at trap
  obtain ⟨w,mw,d⟩ := c.route v (toRoute path)
  have fw : rows.map Prod.fst ++ [f] = ToolIO.frames r k (w-k) := by
    rw [frames,ToolIO.frames,ToolIO.frames,same_command h.past.current d.past.current (by omega)]
  have here := answer.later mw (same_command c.past.current d.past.current mw).symm
  obtain ⟨l,wl,atWrite⟩ := d.header v fw here trap desc sp bp flag
  exact ⟨l,y,o,by omega,atWrite,⟨desc.image,sp.trans reg.sp,bp.trans reg.bp,
    retained.trans ret,argv.move template⟩,cap,base.trans reg.base⟩

private def Accounted (r : KernelRun) (k n target : Nat) : Prop := ProcessView.nr r.state target = 1 ∧
  ∃ rows f o before xs, Offer r k target reply (Grounded r k n) rows f o before xs

private theorem writeNext (first : FirstUser r.state k) (v : Visits r k n target who)
    (channels : ProcessTools.Main.Channels r k (k+n))
    {i j pc count : Nat} {addr : Word} {s : CPU} {f : Frame}
    {es : List ResultIO.Event} {bytes : Bytes} (a : Before r k target i f bytes es j s)
    (call : Call large r.state 1 j) (req : Issuing s pc addr count) (lt : j < target) :
    ProcessView.Endpoint r.state 1 j resultPipe true ∧
      ∃ l, l ≤ target ∧ Next r.state 1 j l ∧ Past r k l i f (es ++ [⟨j,l⟩]) := by
  have nr1 : ProcessView.nr r.state j = 1 := by rw [ProcessView.nr,a.active.toSample.rax,req.call.number]; rfl
  have fd : (r.state j).cpu.GPR[7] = 1 :=
    (a.active.equal.regs.gpr 7).symm.trans req.call.fd
  obtain ⟨l,le,next⟩ := v.goal.next v.kernel v.cov a.active.user lt
  have same := ProcessTools.taken_same (ProcessTools.command_issues v.kernel v.cov v.history)
    next.start next.away (Nat.le_of_lt next.order) (Nat.le_trans le (Nat.le_of_lt v.goal.hi))
    (fun _ _ op => by omega)
  exact ⟨outputEndpoint first v channels a.past.lo (a.high v) call fd,l,le,next,a.past.call next same call⟩

private theorem sendPayload (first : FirstUser r.state k) (v : Visits r k n target who)
    (channels : ProcessTools.Main.Channels r k (k+n))
    {start : Nat} {rows : List (Frame × ResultIO.Observation)} {f : Frame} {o : ResultIO.Observation}
    (again : ∀ l s, start < l → l ≤ target → k ≤ l → ProcessTools.Active r l 1 s →
      ProcessTools.Main.HeaderTrap s 0 → Descriptor s →
      Pipes.taken r k (l-k) .command = stream ((rows ++ [(f,o)]).map Prod.fst) →
      Sources (Grounded r k n) (rows ++ [(f,o)]) →
      Pipes.sent r k (l-k) .result = answers reply (rows ++ [(f,o)]) → Accounted r k n target) :
    ∀ fuel j s es off, start < j → target < j+fuel →
      Before r k target rows.length f
        ((answers reply rows ++ (reply f o).header) ++ (reply f o).body.take off) es j s →
      AnswerAt r k j (Grounded r k n) rows f o →
      ProcessTools.Main.Registers s → Descriptor s → Payload s (reply f o).body off → Accounted r k n target := by
  intro fuel
  induction fuel with
  | zero =>
    intro j s es off _ bound a
    have := a.le
    omega
  | succ fuel ih =>
    intro j s es off early bound a row main desc p
    obtain ⟨m,le,b,call⟩ := a.trap v (pc := 0x2c4) (by decide) main.loaded p.req.site.rip
    have frameEq : rows.map Prod.fst ++ [f] = ToolIO.frames r k (m-k) := by
      rw [row.commands,ToolIO.frames,ToolIO.frames,same_command a.past.current b.past.current le]
    by_cases atEnd : m = target
    · subst m
      have row' : AnswerAt r k target (Grounded r k n) rows f o :=
        ⟨frameEq,row.previous,row.current⟩
      obtain ⟨op,offer⟩ := sampled_chunk (off := off) row' (by rw [b.sent,List.append_assoc])
        b.active.toSample p.req p.buf p.lt
      exact ⟨op,rows,f,o,_,_,offer⟩
    obtain ⟨ep,l,le',next,past⟩ := writeNext first v channels b call p.req (Nat.lt_of_le_of_ne b.le atEnd)
    have lt := next.order
    obtain ⟨t,now,out⟩ := p.returned v.kernel v.cov v.pv b.past.lo
      (Nat.le_trans le' (Nat.le_of_lt v.goal.hi)) next b.active call ep
    rcases out with fail | ⟨_,more,u,path,saved,step⟩
    · exact False.elim (stopped v (bytes := Pipes.sent r k (l-k) .result) main fail
        ⟨le',past,now,rfl⟩)
    have sent : BodyAt r k m (answers reply rows ++ (reply f o).header)
        (reply f o).body off := b.sent
    have c : Before r k target rows.length f
        ((answers reply rows ++ (reply f o).header) ++
          (reply f o).body.take (nextOffset (reply f o).body off)) (es ++ [⟨m,l⟩]) l t :=
      ⟨le',past,now,sent.advance p.lt more⟩
    obtain ⟨q,lq,d⟩ := c.route v (.ofLocal path)
    have reg : ProcessTools.Main.Registers u :=
      main.same saved.mem saved.sp saved.bp saved.cap saved.args
    rcases step with ⟨done,last⟩ | nextPayload
    · obtain ⟨x,y,left,right,zero,kept⟩ := restart last reg.loaded
      have regs : ProcessTools.Main.Registers y :=
        reg.same kept.mem kept.sp kept.bp kept.cap kept.args
      obtain ⟨z,read,zmem,head⟩ := ProcessTools.Main.header (n := 0) right.toSite regs zero (by decide)
      obtain ⟨w,qw,e⟩ := d.route v
        (((Route.ofLocal left.route).append right.route).join (toRoute read))
      refine again w z (by omega) e.le e.past.lo e.active head
        (ProcessTools.Main.descriptorSame desc (zmem.trans (kept.mem.trans saved.mem))) ?_
        (row.previous.snoc row.current) ?_
      · rw [e.past.current.2.2,List.map_append,List.map_cons,List.map_nil,frameEq,ToolIO.frames,ToolIO.frames,
          same_command b.past.current e.past.current (by omega)]
      · rw [e.sent,done,List.take_of_length_le (Nat.le_refl _),List.append_assoc,answers_snoc,Frame.bytes]
    · have row' : AnswerAt r k q (Grounded r k n) rows f o := by
        refine ⟨?_,row.previous,row.current⟩
        rw [frameEq,ToolIO.frames,ToolIO.frames,same_command b.past.current d.past.current (by omega)]
      exact ih q u _ _ (by omega) (by omega) d row' reg
        (ProcessTools.Main.descriptorSame desc saved.mem) nextPayload

private theorem sendHeader (first : FirstUser r.state k) (v : Visits r k n target who)
    (pub : Published r k n target) (channels : ProcessTools.Main.Channels r k (k+n))
    {rows : List (Frame × ResultIO.Observation)} {f : Frame} {o : ResultIO.Observation}
    {main s : CPU} {j : Nat} (h : AtWrite r k target rows f o main j s)
    (reg : ProcessTools.Main.Registers s) (previous : Sources (Grounded r k n) rows)
    (later : ResultIO.AfterHeader r k n j rows.length f)
    (again : ∀ l t, j < l → l ≤ target → k ≤ l → ProcessTools.Active r l 1 t →
      ProcessTools.Main.HeaderTrap t 0 → Descriptor t →
      Pipes.taken r k (l-k) .command = stream ((rows ++ [(f,o)]).map Prod.fst) →
      Sources (Grounded r k n) (rows ++ [(f,o)]) →
      Pipes.sent r k (l-k) .result = answers reply (rows ++ [(f,o)]) → Accounted r k n target) : Accounted r k n target := by
  by_cases atEnd : j = target
  · subst j
    obtain ⟨op,offer⟩ := h.offer previous pub later
    exact ⟨op,rows,f,o,_,_,offer⟩
  obtain ⟨es,a,_⟩ := h.observed
  obtain ⟨ep,l,le,next,past⟩ :=
    writeNext first v channels a h.call h.header.issue (Nat.lt_of_le_of_ne a.le atEnd)
  obtain ⟨t,now,out⟩ := h.header.returned v.kernel v.cov v.pv a.past.lo
    (Nat.le_trans le (Nat.le_of_lt v.goal.hi)) next a.active h.call ep h.flag
  rcases out with fail | ⟨committed,more,u,path,firstBody,saved⟩
  · exact False.elim (stopped v (bytes := Pipes.sent r k (l-k) .result) reg fail
      ⟨le,past,now,rfl⟩)
  have row := (h.offer previous committed later).2
  have b : Before r k target rows.length f
      ((answers reply rows ++ (reply f o).header) ++ (reply f o).body.take 0)
      (es ++ [⟨j,l⟩]) l t :=
    ⟨le,past,now,by rw [more,a.sent,List.take_zero,List.append_nil]⟩
  obtain ⟨q,lq,c⟩ := b.route v (.ofLocal path)
  have jq := Nat.lt_of_lt_of_le next.order lq
  have current : AnswerAt r k q (Grounded r k n) rows f o := by
    refine ⟨?_,previous,row.current⟩
    rw [h.commands,ToolIO.frames,ToolIO.frames,
      same_command a.past.current c.past.current (Nat.le_of_lt jq)]
  exact sendPayload first v channels (rows := rows) (f := f) (o := o) (start := j) again (target+1) q u _ 0
    jq (by omega) c current (reg.same saved.mem saved.sp saved.bp saved.cap saved.args)
    (ProcessTools.Main.descriptorSame h.descriptor saved.mem) firstBody

private theorem drainComplete (fs : List Frame) (valid : ∀ g ∈ fs, g.ok .command) :
    ∀ fuel, (stream fs).length ≤ fuel → drain .command fuel (stream fs) = fs := by
  induction fs with
  | nil => intro fuel _; cases fuel <;> rfl
  | cons f fs ih =>
    obtain ⟨ok,tail⟩ := List.forall_mem_cons.mp valid
    intro fuel len
    change (f.bytes ++ stream fs).length ≤ _ at len
    have size : f.header.length = 5 := rfl
    rw [Frame.bytes,List.length_append,List.length_append,size] at len
    cases fuel with
    | zero => omega
    | succ fuel =>
      change drain .command (fuel+1) (f.bytes ++ stream fs) = _
      rw [drain,parse_encoded ok]
      exact congrArg (List.cons f) (ih tail fuel (by omega))

private theorem cannotExit (first : FirstUser r.state k) (v : Visits r k n target who)
    {l : Nat} {x t : CPU} (lo : k ≤ l) (le : l ≤ target)
    (now : ProcessTools.Active r l 1 x) (path : Route x t)
    (exit : ProcessTools.Main.ExitTrap t) : False := by
  obtain ⟨m,lm,mh,b,call,_⟩ := reach first v v.goal.call v.goal.hi (pc := 0x1b) (by decide)
    exit.loaded exit.site.rip (target+1) l x lo le (by omega) now path
  rcases exit.issue v.kernel v.cov v.pv (Nat.le_trans lo lm)
      (Nat.lt_of_le_of_lt mh v.goal.hi) b with ⟨miss,_⟩ | ⟨_,nr25,terminal⟩
  · exact miss call
  have eq : m = target := Nat.le_antisymm mh (Nat.le_of_not_gt
    (fun lt => terminal target lt (Nat.le_of_lt v.goal.hi) v.goal.user))
  rw [eq] at nr25
  have op := v.goal.operation
  omega

private theorem advanceRead (first : FirstUser r.state k) (v : Visits r k n target who)
    (channels : ProcessTools.Main.Channels r k (k+n)) {j : Nat} {x y : CPU} {fs : List Frame}
    (lo : k ≤ j) (le : j ≤ target) (active : ProcessTools.Active r j 1 x)
    (path : Route x y) (valid : ∀ g ∈ fs, g.ok .command)
    (pending : ProcessTools.Main.Receiving r k j fs y) :
    ∃ l t, j < l ∧ l ≤ target ∧ ProcessTools.Active r l 1 t ∧
      ProcessTools.Main.AfterRead r k l fs t ∧
      Pipes.sent r k (l-k) .result = Pipes.sent r k (j-k) .result := by
  obtain ⟨raw,seen,reading⟩ := pending
  obtain ⟨loaded,_,_,pc,site,ip,_⟩ := reading.offer
  obtain ⟨m,jm,mh,now,call,input,output⟩ :=
    reach first v v.goal.call v.goal.hi site loaded ip (target+1) j x lo le (by omega) active path
  have ready : ProcessTools.Main.Receiving r k m fs y := ⟨raw,input.trans seen,reading⟩
  have bound := Nat.lt_of_le_of_lt mh v.goal.hi
  rcases ready.issue v.kernel first v.cov v.pv valid (Nat.le_trans lo jm) bound now (priorChannels channels bound) with
    ⟨miss,_⟩ | ⟨_,zero,_,_,resume⟩
  · exact (miss call).elim
  have strict : m < target := by
    refine Nat.lt_of_le_of_ne mh ?_
    intro eq
    rw [eq] at zero
    have wanted := v.goal.operation
    omega
  obtain ⟨l,lh,next⟩ := v.goal.next v.kernel v.cov now.user strict
  have hi := Nat.le_trans lh (Nat.le_of_lt v.goal.hi)
  obtain ⟨live,afterRead,_⟩ := resume l hi next
  have same := sent_same v.kernel v.cov v.history next.start next.away
    (Nat.le_of_lt next.order) hi (fun _ _ op => by omega)
  exact ⟨l,_,Nat.lt_of_le_of_lt jm next.order,lh,live,afterRead,same.trans output⟩

private theorem readLoop (first : FirstUser r.state k) (v : Visits r k n target who)
    (channels : ProcessTools.Main.Channels r k (k+n)) {rows : List (Frame × ResultIO.Observation)}
    (valid : ∀ g ∈ rows.map Prod.fst, g.ok .command) :
    ∀ fuel j x y, k ≤ j → j ≤ target → target < j+fuel →
      ProcessTools.Active r j 1 x → Route x y →
      ProcessTools.Main.Receiving r k j (rows.map Prod.fst) y →
      Pipes.sent r k (j-k) .result = answers reply rows →
      ∃ m t f, j < m ∧ Before r k target rows.length f (answers reply rows) [] m t ∧
        ProcessTools.Main.Registers t ∧ BeforeInvoke t f ∧ f.ok .command := by
  intro fuel
  induction fuel with
  | zero => intro j x y lo le bound; omega
  | succ fuel ih =>
    intro j x y lo le bound active path pending sent
    obtain ⟨l,t,jl,lh,now,⟨u,go,out⟩,still⟩ := advanceRead first v channels lo le active path valid pending
    have kl := Nat.le_trans lo (Nat.le_of_lt jl)
    have output := still.trans sent
    rcases out with exit | more | ⟨f,finished⟩
    · exact False.elim (cannotExit first v kl lh now (toRoute go) exit)
    · obtain ⟨m,z,g,lm,rest⟩ :=
        ih l t u kl lh (by omega) now (toRoute go) more output
      exact ⟨m,z,g,Nat.lt_trans jl lm,rest⟩
    · have past : Past r k l rows.length f [] := by
        simpa only [List.length_map] using finished.past
      have atRead : Before r k target rows.length f (answers reply rows) [] l t :=
        ⟨lh,past,now,output⟩
      obtain ⟨m,lm,atStart⟩ := atRead.route v (toRoute go)
      exact ⟨m,u,f,Nat.lt_of_lt_of_le jl lm,atStart,finished.toRegisters,
        ⟨finished.site.ready,finished.site.rip,finished.buffer,finished.sp,finished.bp,finished.cap,
          finished.flag,finished.tag,finished.len,finished.size,finished.data⟩,finished.valid⟩

private theorem receive (first : FirstUser r.state k) (v : Visits r k n target who)
    (channels : ProcessTools.Main.Channels r k (k+n))
    {j : Nat} {s : CPU} {rows : List (Frame × ResultIO.Observation)}
    (le : j ≤ target) (lo : k ≤ j) (active : ProcessTools.Active r j 1 s)
    (start : ProcessTools.Main.HeaderTrap s 0) (desc : Descriptor s)
    (valid : ∀ g ∈ rows.map Prod.fst, g.ok .command)
    (taken : Pipes.taken r k (j-k) .command = stream (rows.map Prod.fst))
    (sent : Pipes.sent r k (j-k) .result = answers reply rows) :
    ∃ q x f, j < q ∧ Before r k target rows.length f (answers reply rows) [] q x ∧
      rows.map Prod.fst ++ [f] = ToolIO.frames r k (q-k) ∧ ProcessTools.Main.Registers x ∧
      BeforeInvoke x f ∧ f.ok .command := by
  have pending : ProcessTools.Main.Receiving r k j (rows.map Prod.fst) s :=
    ⟨[],by rw [List.append_nil]; exact taken,.prefixBytes start desc Resident.nil⟩
  obtain ⟨q,x,f,jq,before,reg,ready,ok⟩ :=
    readLoop first v channels (rows := rows) valid (target+1) j s s lo le (by omega) active (.nil _) pending sent
  have initialFrames : ToolIO.frames r k (j-k) = rows.map Prod.fst := by
    unfold ToolIO.frames
    rw [taken]
    exact drainComplete _ valid _ (Nat.le_refl _)
  obtain ⟨tail,extended⟩ := ProcessTools.frames_mono r k (show j-k ≤ q-k by omega)
  rw [initialFrames] at extended
  have length : (ToolIO.frames r k (q-k)).length = rows.length + 1 := before.past.current.1
  have hit : (ToolIO.frames r k (q-k))[rows.length]? = some f := before.past.current.2.1
  rw [← extended,List.length_append,List.length_map] at length
  rw [← extended,List.getElem?_append_right (by simp),List.length_map,Nat.sub_self] at hit
  have one : tail = [f] := by
    cases tail with
    | nil => simp at hit
    | cons g rest =>
      have eq : g = f := Option.some.inj hit
      rw [List.length_cons] at length
      rw [eq,List.length_eq_zero_iff.mp (show rest.length = 0 by omega)]
  exact ⟨q,x,f,jq,before,by rw [← one,extended],reg,ready,ok⟩

private theorem startup (run : PinnedRun r ed) (first : FirstUser r.state k)
    (v : Visits r k n target who) (fresh : Kernel.Proofs.Direct.ProcessLaunch.FreshVisits) : ∃ j x y, k ≤ j ∧ j ≤ target ∧ ProcessView.FirstVisit r.state 1 j ∧
    ProcessTools.Active r j 1 x ∧ Route x y ∧ ProcessTools.InstallEntry y ∧
    ProcessTools.DataWords y.external ∧ ProcessTools.Main.ReturnPC y.external ∧
    Pipes.taken r k (j-k) .command = [] ∧ Pipes.sent r k (j-k) .result = [] := by
  obtain ⟨j,lo,le,vis⟩ := ProcessTools.visit_induction v.kernel v.cov first
    (fun q => ∃ j, k ≤ j ∧ j ≤ q ∧ ProcessView.FirstVisit r.state 1 j)
    (fun j lo _ vis => ⟨j,lo,Nat.le_refl _,vis⟩)
    (by
      intro q w _ _ next ih
      obtain ⟨j,lo,le,vis⟩ := ih
      exact ⟨j,lo,Nat.le_trans le (Nat.le_of_lt next.order),vis⟩)
    target v.goal.lo (Nat.le_of_lt v.goal.hi) v.goal.user
  have hi := Nat.le_trans le (Nat.le_of_lt v.goal.hi)
  obtain ⟨now,ip,sp,image⟩ := ProcessTools.active_first fresh first v.cov v.pv run.2.1 lo hi vis
  have words := ProcessTools.first_words v.pv run.2.1 hi vis (ProcessTools.guestAt v.pv lo hi vis.1)
  obtain ⟨y,path,entry,data,ret⟩ := ProcessTools.Main.enter image now.ready ip sp words
  exact ⟨j,_,y,lo,le,vis,now,toRoute path,entry,data,ret,
    ProcessTools.taken_first (ProcessTools.command_issues v.kernel v.cov v.history) hi vis,
    sent_first v.kernel v.cov v.history hi vis⟩

private theorem installed (first : FirstUser r.state k) (v : Visits r k n target who)
    {j : Nat} {x y : CPU} {value : BitVec 32}
    (lo : k ≤ j) (le : j ≤ target) (active : ProcessTools.Active r j 1 x)
    (route : Route x y) (result : ProcessTools.Installer.MainResult y value)
    (ret : ProcessTools.Main.ReturnPC y.external)
    (empty : Pipes.taken r k (j-k) .command = []) (quiet : Pipes.sent r k (j-k) .result = []) :
    ∃ l s, l ≤ target ∧ k ≤ l ∧ ProcessTools.Active r l 1 s ∧
      ProcessTools.Main.HeaderTrap s 0 ∧ Descriptor s ∧ Pipes.taken r k (l-k) .command = [] ∧
      Pipes.sent r k (l-k) .result = [] := by
  obtain ⟨z,go,out⟩ := ProcessTools.Main.installed result ret
  have path := route.join (toRoute go)
  rcases out with ⟨_,site,reg⟩ | ⟨_,site,reg,data⟩
  · obtain ⟨u,walk,exit⟩ := ProcessTools.Main.failed site reg.loaded reg.sp reg.ret
    exact False.elim (cannotExit first v lo le active (path.join (toRoute walk)) exit)
  obtain ⟨s,walk,mem,trap⟩ := ProcessTools.Main.firstHeader site reg
  obtain ⟨l,jl,lh,now,_,cmd,sent⟩ := reach first v v.goal.call v.goal.hi (pc := 0xa8)
    (by decide) trap.loaded trap.site.rip (target+1) j x lo le (by omega)
    active (path.join (toRoute walk))
  exact ⟨l,s,lh,Nat.le_trans lo jl,now,trap,
    ProcessTools.Main.initialDescriptor trap.loaded (by rw [mem]; exact data),
    cmd.trans empty,sent.trans quiet⟩

private theorem setupQuiet (v : Visits r k n target who) {j : Nat} (lo : k ≤ j) (hi : j < k+n)
    (number : ProcessView.nr r.state j ∈ [1,4,5,10,12])
    (fd : ProcessView.nr r.state j = 1 → (r.state j).cpu.GPR[7].toNat = 2) :
    Quiet r j := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at number
  refine ⟨fun _ _ op => by omega,?_⟩
  intro call ep op
  exact (v.scratch j lo hi call (fd (by omega))).2 ep

private theorem firstOpen (run : PinnedRun r ed) (first : FirstUser r.state k)
    (v : Visits r k n target who) (fresh : Kernel.Proofs.Direct.ProcessLaunch.FreshVisits)
    (setupReady : Kernel.Proofs.Direct.ProcessSetup.ReadyAtFirstCall)
    (mkdirHandler : Kernel.Proofs.Direct.ProcessSetup.FirstMkdir)
    (files : ProcessView.Files.History large r.state k (k+n)) : ∃ l b z, k ≤ l ∧ l ≤ target ∧ ProcessTools.Active r l 1 b ∧
    ProcessTools.PendingOpen b z 0 ProcessTools.compiler 1 ∧ ProcessTools.Main.ReturnPC z.external ∧
    Pipes.taken r k (l-k) .command = [] ∧ Pipes.sent r k (l-k) .result = [] := by
  obtain ⟨j,x,s,lo,le,vis,active,path,h,data,ret,empty,quiet⟩ := startup run first v fresh
  obtain ⟨w,t,c,u,walk,setup,saved⟩ := h.firstSaved data ret
  obtain ⟨m,jm,mh,now,call,cmd,output,noCalls⟩ :=
    reachPrior first v v.goal.call v.goal.hi (pc := 0x225d) (by decide) setup.mem setup.trap.atTrap.rip
      (target+1) j x lo le (by omega) active (path.join (toRoute walk))
  have start := Nat.le_trans lo jm
  have stop := Nat.lt_of_le_of_lt mh v.goal.hi
  rcases now.issue v.kernel v.cov v.pv start stop setup.mem (i := 0x225d) (by decide)
      setup.trap.atTrap.rip with ⟨no,_⟩ | issued
  · exact False.elim (no call)
  have none : ProcessTools.NoCalls r m := by
    intro q qm called
    rcases Nat.lt_or_ge q j with qj | jq
    · exact vis.2 q qj ⟨called.1,called.2.1⟩
    · exact noCalls q jq qm called
  have mk := setup.evidence now none issued
  have operation : ProcessView.nr r.state m = 12 := by rw [ProcessView.nr,mk.nr]; rfl
  have silent : Quiet r m := ⟨fun _ _ h => by omega,fun _ _ h => by omega⟩
  obtain ⟨l,lh,next⟩ := v.goal.next v.kernel v.cov now.user (silent.strict v.goal mh)
  have limit := Nat.le_trans lh (Nat.le_of_lt v.goal.hi)
  have status := mk.returned files start limit next
    (mk.result setupReady mkdirHandler first v.cov start)
  obtain ⟨b,afterCall,resume,result⟩ := mk.resume v.kernel v.cov v.pv start limit next
  obtain ⟨z,pending,kept⟩ := setup.toOpenSaved saved resume (by rw [result]; exact status)
  obtain ⟨sameIn,sameOut⟩ := silent.streams v.kernel v.cov v.history next limit
  exact ⟨l,b,z,Nat.le_trans start (Nat.le_of_lt next.order),lh,afterCall,pending,
    kept,sameIn.trans (cmd.trans empty),sameOut.trans (output.trans quiet)⟩

private theorem installCall (first : FirstUser r.state k) (v : Visits r k n target who)
    {j pc : Nat} {x u : CPU}
    (lo : k ≤ j) (le : j ≤ target) (active : ProcessTools.Active r j 1 x)
    (path : Route x u) (site : pc ∈ ProcessTools.syscallSites) (loaded : Loaded u.external)
    (ip : u.RIP = pcAt pc) (allowed : (gpr u 0).toNat ∈ [1,4,5,10])
    (fd : gpr u 0 = 1 → gpr u 7 = 2) :
    ∃ m l b, j ≤ m ∧ l ≤ target ∧ ProcessTools.Active r m 1 u ∧ Call large r.state 1 m ∧
      Next r.state 1 m l ∧ ProcessTools.Active r l 1 b ∧ ProcessTools.Resumed u b ∧
      gpr b 0 = (r.state l).cpu.GPR[0] ∧
      Pipes.taken r k (l-k) .command = Pipes.taken r k (j-k) .command ∧
      Pipes.sent r k (l-k) .result = Pipes.sent r k (j-k) .result ∧
      (∀ q, j ≤ q → q < m → ¬ Call large r.state 1 q) := by
  obtain ⟨m,jm,mh,here,call,cmd,sent,none⟩ :=
    reachPrior first v v.goal.call v.goal.hi site loaded ip (target+1) j x lo le (by omega) active path
  have start := Nat.le_trans lo jm
  have stop := Nat.lt_of_le_of_lt mh v.goal.hi
  have number : ProcessView.nr r.state m ∈ [1,4,5,10] := by
    rw [ProcessView.nr,here.toSample.rax]; exact allowed
  have quiet := setupQuiet v start stop
    (show ProcessView.nr r.state m ∈ [1,4,5,10,12] by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at number ⊢
      omega) (by
        intro one
        have value : gpr u 0 = 1 := here.toSample.rax.symm.trans (BitVec.eq_of_toNat_eq one)
        have desc : (r.state m).cpu.GPR[7] = 2 :=
          (here.equal.regs.gpr 7).symm.trans (fd value)
        rw [desc]; rfl)
  obtain ⟨l,lh,next⟩ := v.goal.next v.kernel v.cov here.user (quiet.strict v.goal mh)
  have top := Nat.le_trans lh (Nat.le_of_lt v.goal.hi)
  rcases here.issue v.kernel v.cov v.pv start stop loaded site ip with ⟨miss,_⟩ | issued
  · exact (miss call).elim
  have stable : ProcessView.nr r.state m ∈ ProcessTools.ordinaryCalls :=
    (by decide : ∀ a ∈ ([1,4,5,10] : List Nat), a ∈ ProcessTools.ordinaryCalls) _ number
  have noOut : ∀ p, ¬ ProcessView.output (r.state m) 1 p := by
    intro p
    unfold ProcessView.output
    unfold ProcessView.nr at number
    simp only [List.mem_cons,List.not_mem_nil,or_false] at number
    rcases number with eq|eq|eq|eq <;> rw [eq] <;> exact id
  obtain ⟨b,now,post,result⟩ :=
    issued.keptReturn here.toSample v.kernel v.cov v.pv start top next stable noOut
  obtain ⟨i,o⟩ := quiet.streams v.kernel v.cov v.history next top
  exact ⟨m,l,b,jm,lh,here,call,next,now,post,result,i.trans cmd,o.trans sent,none⟩

private def FileOpen (r : KernelRun) (target : Nat) (j : Nat) : Prop := ∀ q, j ≤ q → q ≤ target → ProcessView.User r.state q 1 →
  Harness.Proofs.ProcessToolFiles.NoRebind r j q →
    ∃ o u, ProcessView.Files.File (r.state q) 1 2 o u

private theorem openedAtTwo (v : Visits r k n target who)
    (files : ProcessView.Files.History large r.state k (k+n))
    (openTwo : Harness.Proofs.ProcessWorkspace.OpenTwo r k n)
    (openHistory : Harness.Proofs.ProcessToolFiles.OpenHistory r k (k+n))
    {j l : Nat} {b : CPU} (lo : k ≤ j) (le : l ≤ target)
    (call : Call large r.state 1 j) (four : (r.state j).cpu.GPR[0] = 4)
    (next : Next r.state 1 j l) (result : gpr b 0 = (r.state l).cpu.GPR[0])
    (ok : (gpr b 0).msb = false) : gpr b 0 = 2 ∧ FileOpen r target l := by
  have top := Nat.le_trans le (Nat.le_of_lt v.goal.hi)
  have number : ProcessView.Files.Number (r.state j) 1 := by
    unfold ProcessView.Files.Number
    rw [four]
    exact .inl (by decide)
  obtain ⟨t,before,app,returned,_⟩ := files.returned 1 j l lo top call number next
  have same := result.trans returned
  have bound := Nat.le_trans (Nat.le_of_lt before) top
  have pos : (r.state t).cpu.GPR[0].toInt ≥ 0 := by
    rw [← same]
    exact BitVec.toInt_nonneg_of_msb_false ok
  have two := openTwo j lo (Nat.lt_of_lt_of_le next.order top) call four t bound app pos
  have effect := (files.applied 1 j t lo bound call number app).result.resolve_left
    (Int.not_lt_of_ge pos)
  rw [ProcessView.Files.Success,four] at effect
  obtain ⟨o,u,file,_⟩ := effect
  refine ⟨by rw [same]; exact BitVec.eq_of_toNat_eq two,?_⟩
  intro q lq qh user no
  have hi := Nat.le_trans qh (Nat.le_of_lt v.goal.hi)
  have pid := (ProcessTools.tools_pid v.kernel (v.cov.mono (Nat.le_of_lt
    (Nat.lt_of_lt_of_le next.order top))) next.start).trans
    (ProcessTools.tools_pid v.kernel (v.cov.mono hi) user).symm
  have protectedFile : Harness.Proofs.ProcessToolFiles.NoRebind r t q := by
    intro m tm mq issued
    rcases Nat.lt_or_ge m l with early | late
    · exact False.elim (next.away m (Nat.lt_of_lt_of_le app.order tm) early
        ⟨issued.1,issued.2.1⟩)
    · exact no m late mq issued
  have tq := Nat.lt_of_lt_of_le before lq
  have stable := openHistory j t q lo tq hi call four app pos user pid protectedFile
    o u file q (Nat.le_of_lt tq) (Nat.le_refl _)
  rw [two] at stable
  exact ⟨o,u,stable.1⟩

private theorem fileProgress (v : Visits r k n target who)
    (files : ProcessView.Files.History large r.state k (k+n))
    {j m l amount : Nat} {b : CPU} (live : FileOpen r target j)
    (lo : k ≤ j) (jm : j ≤ m) (lh : l ≤ target)
    (none : ∀ q, j ≤ q → q < m → ¬ Call large r.state 1 q)
    (call : Call large r.state 1 m) (next : Next r.state 1 m l)
    (op : (r.state m).cpu.GPR[0] = 1) (fd : (r.state m).cpu.GPR[7] = 2)
    (len : (r.state m).cpu.GPR[2].toNat = amount) (pos : 0 < amount)
    (result : gpr b 0 = (r.state l).cpu.GPR[0]) :
    FileOpen r target l ∧ gpr b 0 ≠ 0xfffffffffffffff5 ∧
      ((gpr b 0).msb = false → 0 < (gpr b 0).toNat ∧ (gpr b 0).toNat ≤ amount) := by
  have ml := next.order
  have start := Nat.le_trans lo jm
  have top := Nat.le_trans lh (Nat.le_of_lt v.goal.hi)
  have file := live m jm (Nat.le_trans (Nat.le_of_lt ml) lh) next.start
    (fun q jq qm issued => (none q jq qm issued).elim)
  have number : ProcessView.Files.Number (r.state m) 1 := by
    unfold ProcessView.Files.Number
    rw [op,fd]
    exact .inr ⟨by decide,file⟩
  obtain ⟨t,before,app,returned,_⟩ := files.returned 1 m l start top call number next
  have same := result.trans returned
  have bound := Nat.le_trans (Nat.le_of_lt before) top
  have called : Call pin r.state 1 m := by rw [pin_eq_pinned]; exact call
  have one : (r.state m).cpu.GPR[0].toNat = 1 := by rw [op]; rfl
  have retry := Kernel.Proofs.Direct.ProcessFiles.writeNoRetry (booted (r := r)) (v.cov.mono bound) called one app
  refine ⟨?_,by rw [same]; exact retry,?_⟩
  · intro q lq qh user no
    apply live q (by omega) qh user
    intro p jp pq issued
    rcases Nat.lt_trichotomy p m with early | eq | late
    · exact (none p jp early issued).elim
    · subst p
      rw [ProcessView.nr,op]; decide
    · rcases Nat.lt_or_ge p l with pl | lp
      · exact (next.away p late pl ⟨issued.1,issued.2.1⟩).elim
      · exact no p lp pq issued
  · intro ok
    have nonneg : (r.state t).cpu.GPR[0].toInt ≥ 0 := by
      rw [← same]
      exact BitVec.toInt_nonneg_of_msb_false ok
    have effect := (files.applied 1 m t start bound call number app).result.resolve_left
      (Int.not_lt_of_ge nonneg)
    rw [ProcessView.Files.Success,one] at effect
    obtain ⟨_,_,_,_,_,_,limit,zero,_⟩ := effect
    rw [len] at limit zero
    rw [same]
    exact ⟨Nat.pos_of_ne_zero (fun h => Nat.ne_of_gt pos (zero h)),
      Nat.le_trans limit (Nat.min_le_left _ _)⟩

private theorem installWrites (first : FirstUser r.state k) (v : Visits r k n target who)
    (files : ProcessView.Files.History large r.state k (k+n)) {y : CPU} {e : ToolsEffects.Entry}
    (mem : Loaded y.external) (entry : e ∈ ToolsEffects.manifest) :
    ∀ fuel j x s offset, k ≤ j → j ≤ target → target < j+fuel →
      ProcessTools.Active r j 1 x → Route x s → FileOpen r target j →
      ProcessTools.Installer.Writing y s e 2 0x1060 offset →
      ∃ l b t value, j < l ∧ l ≤ target ∧ ProcessTools.Active r l 1 b ∧
        Route b t ∧ ProcessTools.Installer.Finished y t value ∧
        Pipes.taken r k (l-k) .command = Pipes.taken r k (j-k) .command ∧
        Pipes.sent r k (l-k) .result = Pipes.sent r k (j-k) .result := by
  intro fuel
  induction fuel with
  | zero => intro j x s offset lo le bound; omega
  | succ fuel ih =>
    intro j x s offset lo le bound active route live writing
    obtain ⟨u,go,trap⟩ := writing.offer entry
    obtain ⟨m,l,b,jm,lh,here,call,next,now,post,result,input,output,none⟩ :=
      installCall first v (pc := 0x1072) lo le active (route.join (toRoute go)) (by decide)
        (trap.diff.live mem) trap.site.rip (by rw [trap.nr]; decide) (fun _ => trap.desc)
    have ml := next.order
    have size : (r.state m).cpu.GPR[2].toNat = e.size-offset := by
      have small := (ProcessTools.Installer.fileRange entry).2.1
      have count : (r.state m).cpu.GPR[2] = Controller.word (e.size-offset) :=
        (here.equal.regs.gpr 2).symm.trans trap.size
      rw [count,Controller.natWord (by omega)]
    obtain ⟨held,retry,progress⟩ := fileProgress v files live lo jm lh none call next
      (here.toSample.rax.trans trap.nr) ((here.equal.regs.gpr 7).symm.trans trap.desc)
      size (Nat.sub_pos_of_lt writing.remaining) result
    cases neg : (gpr b 0).msb with
    | true =>
      obtain ⟨t,path,done⟩ := trap.failure post retry neg
      exact ⟨l,b,t,_,by omega,lh,now,toRoute path,done,input,output⟩
    | false =>
      obtain ⟨pos,lim⟩ := progress neg
      obtain ⟨t,path,again | ⟨_,done⟩⟩ := trap.success post entry retry neg pos lim
      · obtain ⟨q,c,z,value,lq,qh,atQ,walk,endState,cmd,sent⟩ :=
          ih l b t _ (by omega) lh (by omega) now (toRoute path) held again
        exact ⟨q,c,z,value,by omega,qh,atQ,walk,endState,cmd.trans input,sent.trans output⟩
      · exact ⟨l,b,t,_,by omega,lh,now,toRoute path,done,input,output⟩

private theorem installRow (first : FirstUser r.state k) (v : Visits r k n target who)
    (files : ProcessView.Files.History large r.state k (k+n))
    (openTwo : Harness.Proofs.ProcessWorkspace.OpenTwo r k n)
    (openHistory : Harness.Proofs.ProcessToolFiles.OpenHistory r k (k+n))
    {j i : Nat} {x s z : CPU} {e : ToolsEffects.Entry}
    {acc : BitVec 32} (lo : k ≤ j) (le : j ≤ target)
    (active : ProcessTools.Active r j 1 x) (path : Route x s)
    (pending : ProcessTools.PendingOpen s z i e acc) :
    ∃ l b t ok, j < l ∧ l ≤ target ∧ ProcessTools.Active r l 1 b ∧ Route b t ∧
      ProcessTools.Installer.FileDone z t ok ∧
      Pipes.taken r k (l-k) .command = Pipes.taken r k (j-k) .command ∧
      Pipes.sent r k (l-k) .result = Pipes.sent r k (j-k) .result := by
  have mem := pending.call.mem
  have entry := List.mem_of_getElem? pending.call.entry
  obtain ⟨a,u,walk,op⟩ := pending.openTrap
  obtain ⟨m,l,b,jm,lh,here,call,next,now,post,result,input,output,_⟩ :=
    installCall first v (pc := 0x21f0) lo le active (path.join (toRoute walk)) (by decide)
      (op.diff.live mem) op.site.rip (by rw [op.nr]; decide)
      (by rw [op.nr]; intro eq; exact ((by decide : (4 : Word) ≠ 1) eq).elim)
  have ml := next.order
  obtain ⟨y,toFile,out⟩ := op.back post
  rcases out with ⟨_,failed⟩ | ⟨ok,opened⟩
  · exact ⟨l,b,y,false,by omega,lh,now,toRoute toFile,failed,input,output⟩
  obtain ⟨fd,live⟩ := openedAtTwo v files openTwo openHistory (Nat.le_trans lo jm) lh call (here.toSample.rax.trans op.nr)
    next result ok
  rw [fd] at opened
  obtain ⟨start,steps,writing⟩ := opened.enter mem entry
  obtain ⟨q,c,t,value,lq,qh,atWrite,toEnd,done,cmd,sent⟩ :=
    installWrites first v files (opened.diff.live mem) entry (target+1) l b start 0
      (by omega) lh (by omega) now (toRoute (toFile.join steps)) live writing
  obtain ⟨w,finish,close⟩ := done.close opened mem
  obtain ⟨d,p,f,qd,ph,_,_,edge,atClose,back,_,noIn,noOut,_⟩ :=
    installCall first v (pc := 0x2219) (by omega) qh atWrite (toEnd.join (toRoute finish))
      (by decide) (close.diff.live mem) close.site.rip (by rw [close.nr]; decide)
      (by rw [close.nr]; intro eq; exact ((by decide : (5 : Word) ≠ 1) eq).elim)
  have dp := edge.order
  have cmd' := noIn.trans (cmd.trans input)
  have sent' := noOut.trans (sent.trans output)
  obtain ⟨g,go,closed⟩ := close.back back
  rcases closed with ⟨_,failed⟩ | ⟨_,change⟩
  · exact ⟨p,f,g,false,by omega,ph,atClose,toRoute go,failed,cmd',sent'⟩
  obtain ⟨h,vv,chmodPath,chmod⟩ := change.enter mem
  obtain ⟨u',p',f',pu,ph',_,_,edge',atMode,back',_,noIn',noOut',_⟩ :=
    installCall first v (pc := 0x225d) (by omega) ph atClose (toRoute (go.join chmodPath))
      (by decide) (chmod.diff.live (change.diff.live mem)) chmod.atTrap.rip
      (by rw [chmod.nr]; decide) (by rw [chmod.nr]; intro eq; exact ((by decide : (10 : Word) ≠ 1) eq).elim)
  have up := edge'.order
  have resumed : ProcessTools.Wrapper.Resumed vv f' := by
    refine ⟨back'.ready,back'.ip,back'.mem,?_⟩
    intro d hd
    exact back'.regs d ((by decide : ∀ i ∈ ToolsArgs.libFixed,
      i ∈ ProcessTools.unchangedRegs) d hd)
  obtain ⟨last,route,settled⟩ := chmod.finish change mem resumed
  exact ⟨p',f',last,_,by omega,ph',atMode,toRoute route,settled,
    noIn'.trans cmd',noOut'.trans sent'⟩

private def Started (r : KernelRun) (k target : Nat) : Prop := ∃ l s, l ≤ target ∧ k ≤ l ∧ ProcessTools.Active r l 1 s ∧
  ProcessTools.Main.HeaderTrap s 0 ∧ Descriptor s ∧ Pipes.taken r k (l-k) .command = [] ∧
  Pipes.sent r k (l-k) .result = []

private theorem installAll (first : FirstUser r.state k) (v : Visits r k n target who)
    (files : ProcessView.Files.History large r.state k (k+n))
    (openTwo : Harness.Proofs.ProcessWorkspace.OpenTwo r k n)
    (openHistory : Harness.Proofs.ProcessToolFiles.OpenHistory r k (k+n)) : ∀ fuel i j x s z e acc, i < 4 → 4 ≤ i+fuel → k ≤ j → j ≤ target →
    ProcessTools.Active r j 1 x → Route x s → ProcessTools.PendingOpen s z i e acc →
    ProcessTools.Main.ReturnPC z.external → Pipes.taken r k (j-k) .command = [] →
    Pipes.sent r k (j-k) .result = [] → Started r k target := by
  intro fuel
  induction fuel with
  | zero => intro i j x s z e acc lt bound; omega
  | succ fuel ih =>
    intro i j x s z e acc lt bound lo le active path pending ret empty quiet
    obtain ⟨l,b,t,ok,jl,lh,now,walk,done,cmd,sent⟩ := installRow first v files openTwo openHistory lo le active path pending
    obtain ⟨y,advance,diff,caller,ready⟩ := done.boundaryChanged pending.frame pending.call
    have kept := ret.setup diff
    have route : Route b y := walk.join (toRoute advance)
    have kl := Nat.le_trans lo (Nat.le_of_lt jl)
    have emptyIn := cmd.trans empty
    have noOutput := sent.trans quiet
    by_cases last : i + 1 = 4
    · rw [last] at ready
      obtain ⟨main,back,mem,result⟩ := ready.returnMainSame caller
      exact installed first v kl lh now (route.join (toRoute back)) result (by rw [mem]; exact kept)
        emptyIn noOutput
    · obtain ⟨nextState,entry,delta,following⟩ := ready.nextFileChanged caller (by omega) (by omega)
      exact ih (i+1) l b y nextState entry _ (by omega) (by omega)
        kl lh now route following (kept.setup delta) emptyIn noOutput

private theorem initialRead (run : PinnedRun r ed) (first : FirstUser r.state k)
    (v : Visits r k n target who) (fresh : Kernel.Proofs.Direct.ProcessLaunch.FreshVisits)
    (setupReady : Kernel.Proofs.Direct.ProcessSetup.ReadyAtFirstCall)
    (mkdirHandler : Kernel.Proofs.Direct.ProcessSetup.FirstMkdir)
    (files : ProcessView.Files.History large r.state k (k+n))
    (openTwo : Harness.Proofs.ProcessWorkspace.OpenTwo r k n)
    (openHistory : Harness.Proofs.ProcessToolFiles.OpenHistory r k (k+n)) : Started r k target := by
  obtain ⟨l,b,z,lo,le,active,pending,ret,empty,quiet⟩ := firstOpen run first v fresh setupReady mkdirHandler files
  exact installAll first v files openTwo openHistory 4 0 l b b z ProcessTools.compiler 1 (by decide) (by decide)
    lo le active (.nil _) pending ret empty quiet

private theorem cycle (first : FirstUser r.state k) (v : Visits r k n target who)
    (pub : Published r k n target) (channels : ProcessTools.Main.Channels r k (k+n))
    (bad : InvalidText) (commands : Commands r k n) : ∀ fuel j s (rows : List (Frame × ResultIO.Observation)), target < j+fuel →
    j ≤ target → k ≤ j → ProcessTools.Active r j 1 s → ProcessTools.Main.HeaderTrap s 0 → Descriptor s →
    (∀ g ∈ rows.map Prod.fst, g.ok .command) →
    Pipes.taken r k (j-k) .command = stream (rows.map Prod.fst) →
    Sources (Grounded r k n) rows → Pipes.sent r k (j-k) .result = answers reply rows →
    Accounted r k n target := by
  intro fuel
  induction fuel with
  | zero => intro j s rows bound le; omega
  | succ fuel ih =>
    intro j s rows bound le lo active head desc valid taken previous sent
    obtain ⟨m,x,f,jm,before,frames,regs,start,ok⟩ :=
      receive first v channels (rows := rows) le lo active head desc valid taken sent
    obtain ⟨q,y,o,mq,atWrite,main⟩ := invoke v bad commands before frames regs start
    refine sendHeader first v pub channels atWrite main previous (laterCalls first v channels atWrite main) ?_
    intro l t ql lh kl now trap kept input sources output
    refine ih l t (rows ++ [(f,o)]) (by omega) lh kl now trap kept ?_ input sources output
    intro g mem
    rw [List.map_append,List.map_cons,List.map_nil] at mem
    rcases List.mem_append.mp mem with old | last
    · exact valid g old
    · obtain rfl := List.mem_singleton.mp last
      exact ok

end Publication

open Publication

theorem physicalOffer {r : KernelRun} {ed : Controller.Edition}
    {k n target : Nat} {who : Attribution}
    (run : PinnedRun r ed) (first : FirstUser r.state k)
    (v : Visits r k n target who) (pub : Published r k n target)
    (fresh : Kernel.Proofs.Direct.ProcessLaunch.FreshVisits)
    (setupReady : Kernel.Proofs.Direct.ProcessSetup.ReadyAtFirstCall)
    (mkdirHandler : Kernel.Proofs.Direct.ProcessSetup.FirstMkdir)
    (files : ProcessView.Files.History large r.state k (k+n))
    (openTwo : Harness.Proofs.ProcessWorkspace.OpenTwo r k n)
    (openHistory : Harness.Proofs.ProcessToolFiles.OpenHistory r k (k+n))
    (channels : ProcessTools.Main.Channels r k (k+n))
    (bad : InvalidText) (commands : Commands r k n) :
    ProcessView.nr r.state target = 1 ∧
      ∃ rows f o before xs, Offer r k target reply (Grounded r k n) rows f o before xs := by
  obtain ⟨j,s,le,lo,active,head,desc,empty,quiet⟩ := initialRead run first v fresh setupReady mkdirHandler files openTwo openHistory
  exact cycle first v pub channels bad commands (target+1) j s [] (by omega) le lo active head desc (by simp) empty
    (by intro i f o hit; cases i <;> cases hit) quiet

end JobChannel.HTTPS.Agent.ProcessResults
