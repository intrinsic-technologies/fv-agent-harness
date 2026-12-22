import Harness.Spec.Service.Security

variable [deployment : Harness.Spec.Deployment]

/-! Clocks count physical steps. With first user boundary `k`, the cut `k+n` includes the
effects of steps `k` through `k+n-1`. A user instruction entering a function is visible
immediately, even if the call never returns. An interrupt that resumes at the entry address
does not enter it again. -/
set_option autoImplicit false

namespace Harness.Spec.Headline

open Kernel.Spec.Machine Kernel.Spec.Layout Kernel.Spec.Guarantees
open JobChannel (Bytes)
open JobChannel.HTTPS.Agent JobChannel.HTTPS.Agent.ServiceElf
open Harness.Spec.ServiceSlot Harness.Spec.ServiceSecurity
open scoped JobChannel.Startup.Virtual

/-! Offsets from the entry address of the pinned service image. -/
namespace ServiceSite

/-- Entry of the linked memcpy routine. -/
def copy : Nat := 0x1f
/-- Entry of net_connect, before choosing the TCP source port and initial sequence number. -/
def connect : Nat := 0x2a3
/-- Entry of the linked time routine. -/
def wallTime : Nat := 0xf8e
/-- Entry of mbedtls_psa_external_get_random in the platform glue. -/
def entropy : Nat := 0x121f
/-- Entry of fill, the random generator callback in the TLS glue. -/
def rng : Nat := 0x1615
/-- Entry of send_block, the send callback registered by secure_start. -/
def sendBlock : Nat := 0x1630
/-- Entry of receive_block, the receive callback registered by secure_start. -/
def receiveBlock : Nat := 0x1685
/-- Return from mbedtls_ssl_write in secure_send. -/
def writeResume : Nat := 0x1764
/-- Return from mbedtls_ssl_read in secure_read. -/
def readResume : Nat := 0x17d9
/-- Return from the post-read now_ns call in secure_read. -/
def clockResult : Nat := 0x17ec
/-- Final OR of the clock failure mask into the read count in secure_read. -/
def applyMask : Nat := 0x180f
/-- Start of the secure_read epilogue, with the signed result in EBX. -/
def readExit : Nat := 0x1812
/-- Entry of erase, the volatile zeroing loop. -/
def erase : Nat := 0x18cc
/-- Entry of post, with the HTTP body pointer and length in RSI and EDX. -/
def post : Nat := 0x1a82
/-- Return from secure_read in take, the HTTP input routine. -/
def takeResume : Nat := 0x2368
/-- Return from consume_page in main. -/
def pageConsumed : Nat := 0x49b8
/-- Return from post in main. -/
def postResume : Nat := 0x4aed
/-- Branch on the post result in main. -/
def postBranch : Nat := 0x4aef
/-- Call of unavailable in main after a failed post or reply conversion. -/
def postFailure : Nat := 0x4bf6
/-- Entry of unavailable, which clears the record and writes the fixed failure frame. -/
def unavailable : Nat := 0x4c0f
/-- Entry of mbedtls_aes_init, the first linked Mbed TLS routine. -/
def libraryStart : Nat := 0x4c6e
/-- Exclusive end of the linked Mbed TLS code at the end of the ELF text section. -/
def textEnd : Nat := 0x26d6b

end ServiceSite

def serviceUser (r : KernelRun) (t : Nat) : Bool :=
  (r.state t).cpu.CPL == 3 &&
    c6iMetalLayout.activeSlotOfCR3 (r.state t).cpu.CR3 == some 0

def serviceArrival (r : KernelRun) (t : Nat) (off : Nat) : Bool :=
  serviceUser r t && serviceUser r (t+1) && (r.state (t+1)).cpu.RIP == pcAt off

def serviceBytes (r : KernelRun) (t : Nat) (p : Word) (len : Nat) : Bytes :=
  (List.range len).map fun i => memByte (slotCpu r t).external (bump p i)

/-- `result` is the signed return count if the caller has regained control. -/
structure TlsWrite where
  tick : Nat
  bytes : Bytes
  result : Option Int := none

def TlsWrite.accepted (w : TlsWrite) : Bytes :=
  w.bytes.take (w.result.getD 0).toNat

structure TlsExchange where
  tick : Nat
  body : Bytes
  writes : List TlsWrite := []
  reads : List Bytes := []

def TlsExchange.offered (x : TlsExchange) : Bytes :=
  match x.writes with
  | [] => []
  | last :: earlier => earlier.reverse.flatMap TlsWrite.accepted ++ last.bytes

def TlsExchange.sent (x : TlsExchange) : Bytes :=
  x.writes.reverse.flatMap TlsWrite.accepted

def observeTls (r : KernelRun) (t : Nat) (xs : List TlsExchange) : List TlsExchange :=
  let s := (r.state (t+1)).cpu
  let buf := serviceBytes r (t+1) (gpr s 6)
  let x := xs.headD { tick := t+1, body := [] }
  let rc := (dword s 0).toInt
  if serviceArrival r t ServiceSite.post then
    { tick := t+1, body := buf (dword s 2).toNat } :: xs
  else if serviceArrival r t SecureForeign.mbedtls_ssl_write.pc then
    let w : TlsWrite := { tick := t+1, bytes := buf (gpr s 2).toNat }
    { x with writes := w :: x.writes } :: xs.drop 1
  else if serviceArrival r t ServiceSite.writeResume then
    match x.writes with
    | w :: ws => { x with writes := { w with result := some rc } :: ws } :: xs.drop 1
    | [] => xs
  else if serviceArrival r t ServiceSite.readResume && 0 < rc then
    let block := serviceBytes r (t+1) inBuf rc.toNat
    { x with reads := block :: x.reads } :: xs.drop 1
  else xs

def tlsAttempts (r : KernelRun) (k n : Nat) : List TlsExchange :=
  ((List.range n).foldl (fun xs i => observeTls r (k+i) xs) []).reverse

def tlsOut (r : KernelRun) (k n : Nat) : List Bytes :=
  ((tlsAttempts r k n).filter fun x => !x.writes.isEmpty).map TlsExchange.offered

def tlsIn (r : KernelRun) (k n : Nat) : List Bytes :=
  ((tlsAttempts r k n).filter fun x => !x.reads.isEmpty).map fun x => x.reads.reverse.flatten

def tlsExchanges (r : KernelRun) (k n : Nat) : List (Bytes × Bytes) :=
  (tlsAttempts r k n).filterMap fun x =>
    let raw := Http.response x.reads.reverse
    if raw = [] then none else some (x.body, raw)

def SameProviderReplies (r : KernelRun) (k n : Nat) (r' : KernelRun) (k' m : Nat) : Prop :=
  tlsIn r k n = tlsIn r' k' m

def tlsSetupBefore (r : KernelRun) (stop : Nat) : Nat → List SetupOp → Prop
  | _, [] => True
  | start, op :: ops =>
    ∃ i j, start ≤ i ∧ i < j ∧ j + 1 < stop ∧
      serviceArrival r i op.fn.pc = true ∧ op.input (slotCpu r (i+1)) ∧
      serviceUser r j = true ∧ serviceUser r (j+1) = true ∧
      (r.state (j+1)).cpu.RIP = stackTop (slotCpu r (i+1)) ∧
      stackPtr (r.state (j+1)).cpu = stackPtr (r.state (i+1)).cpu + 8 ∧
      op.success (slotCpu r (j+1)) ∧ tlsSetupBefore r stop (j+1) ops

def TlsExchange.Authorized (r : KernelRun) (token : Bytes) (x : TlsExchange) : Prop :=
  let header := Http.header token x.body.length
  let message := header ++ x.body
  x.offered <+: message ∧ x.sent <+: message ∧
  (x.reads ≠ [] → x.sent = message) ∧
  ∀ before w after, x.writes.reverse = before ++ w :: after →
    let used := (before.flatMap TlsWrite.accepted).length
    let rest := if used < header.length then header.drop used
                else x.body.drop (used - header.length)
    w.bytes = rest.take 16384 ∧ WriteArgs (slotCpu r w.tick) w.bytes ∧
    memByte (slotCpu r w.tick).external verifiedAddr = 1 ∧
    tlsSetupBefore r w.tick x.tick (setupOrder ++ confirmation) ∧
    (after ≠ [] → ∃ count, w.result = some count ∧ 0 < count ∧ count.toNat ≤ w.bytes.length)

namespace ProviderHistory
open JobChannel.Provider JobChannel.Harness

def consume (budget : Nat) : Tokens → Bytes → Option Bytes
  | [], raw => some raw
  | tok :: toks, raw => do
    let (found, rest) ← JobChannel.Provider.next budget (Tools.ws raw)
    guard (tok = found)
    consume budget toks rest

def outputStart (budget : Nat) : Members → Bytes → Option Bytes
  | [], _ => none
  | (key, v) :: fields, raw => do
    let rest ← consume budget [.str key, .colon] raw
    if key = literal "output" then consume budget [.leftArr] rest
    else outputStart budget fields (← consume budget (v.render ++ [.comma]) rest)

def slices (budget : Nat) : List Value → Bytes → Option (List Bytes)
  | [], _ => some []
  | v :: vs, raw => do
    let item := Tools.ws raw
    let rest ← consume budget v.render item
    let piece := item.take (item.length - rest.length)
    match vs with
    | [] => return [piece]
    | _ :: _ => return piece :: (← slices budget vs (← consume budget [.comma] rest))

def retained (raw : Bytes) : Option Bytes := do
  let .obj fields ← document raw | none
  let values ← JobChannel.Provider.array fields "output"
  let body ← consume raw.length [.leftObj] raw
  let items ← outputStart raw.length fields body
  return List.intercalate [44] (← slices raw.length values items)

end ProviderHistory

/-- The HTTP body also carries the provider's original output objects, including reasoning
items that core never sees. -/
def authorizedPosts (r : KernelRun) (k : Nat) (token : Bytes) :
    History.State → Bytes → List TlsExchange → Prop
  | _, _, [] => True
  | h, used, x :: xs =>
    ∃ query,
      let consumed := used ++ (JobChannel.Harness.Frame.request query).bytes
      let checked := History.check h query
      let raw := Http.response x.reads.reverse
      consumed <+: Pipes.taken r k (x.tick - k) .request ∧
      consumed <+: Pipes.sent r k (x.tick - k) .request ∧
      checked.2 = x.body ∧ x.body ≠ [] ∧ x.Authorized r token ∧
      (xs ≠ [] → ∃ answer fragment,
        JobChannel.HTTPS.decode (History.config []).model raw = some answer ∧
        ProviderHistory.retained raw = some fragment ∧
        authorizedPosts r k token
          (History.deliver checked.1 answer.body fragment).1 consumed xs)

def tlsAccepted (r : KernelRun) (k n : Nat) : Bytes :=
  (tlsAttempts r k n).flatMap TlsExchange.sent

def tlsAttempted (r : KernelRun) (k n : Nat) : List (Nat × Bytes) :=
  (List.range n).filterMap fun i =>
    if serviceArrival r (k+i) SecureForeign.mbedtls_ssl_write.pc then
      let cpu := (r.state (k+i+1)).cpu
      some ((tlsAccepted r k i).length, serviceBytes r (k+i+1) (gpr cpu 6) (gpr cpu 2).toNat)
    else none

def AuthorizedWrites (r : KernelRun) (k n : Nat) : Prop :=
  match Main.bootKey r k with
  | none =>
    tlsOut r k n = [] ∧ tlsAttempted r k n = [] ∧ tlsAccepted r k n = [] ∧
    ∀ i < n, Transport.entered Harness.Spec.Runtime.large r.state (k+i) 0 →
      gpr (r.state (k+i)).cpu 0 ≠ 34
  | some token =>
    let attempts := tlsAttempts r k n
    let stream := attempts.flatMap fun x => Http.header token x.body.length ++ x.body
    authorizedPosts r k token History.initial [] attempts ∧
    (attempts.map fun x => x.body.length).sum ≤ JobChannel.HTTPS.allowance ∧
    tlsAccepted r k n <+: stream ∧
    ∀ p ∈ tlsAttempted r k n, p.2 <+: stream.drop p.1

/-- Fixed buffers wiped by `post` and `secure_finish`. -/
def temporaryBuffersClear (s : SlotCPU) : Prop :=
  Contains s.external inBuf 16396 (fun _ => 0) ∧
  Contains s.external lineBuf 8193 (fun _ => 0) ∧ ZeroArena s.external

def requestsWiped (r : KernelRun) (k t : Nat) : Prop :=
  ∀ i, k ≤ i → i < t → serviceArrival r i ServiceSite.post = true →
    ∃ j, i < j ∧ j < t ∧ serviceArrival r j ServiceSite.postResume = true ∧
      Contains (slotCpu r (j+1)).external (localBase (slotCpu r (i+1))) 1408 (fun _ => 0) ∧
      temporaryBuffersClear (slotCpu r (j+1))

def KeyScrubbed (r : KernelRun) (k n : Nat) : Prop :=
  let t := k + n
  let s := slotCpu r t
  let cleared := Contains s.external access accessSize (fun _ => 0)
  let key := Main.bootKey r k
  (∀ a, k ≤ a → a < t → serviceArrival r a ServiceSite.pageConsumed = true →
    ClearPage s ∧
    ((∀ i, a < i → i < t → serviceArrival r i ServiceSite.erase = true →
      gpr (r.state (i+1)).cpu 7 ≠ access) → KeyLive s key)) ∧
  (serviceUser r t = true → memLoad s.external s.RIP 16 = 0x050f →
    let pipe := gpr s 0 = 0 ∨ gpr s 0 = 1
    let exitCall := gpr s 0 = 25
    (pipe ∨ exitCall) →
      ClearPage s ∧ requestsWiped r k t ∧ temporaryBuffersClear s ∧
      (exitCall → cleared) ∧
      (pipe → apart (gpr s 6) (gpr s 2).toNat ∧
        (s.RIP = pcAt CodePort.failure.site → cleared) ∧
        (s.RIP ≠ pcAt CodePort.failure.site → KeyLive s key)))

inductive ReadClockFailure where
  | zeroClock
  | expired

def ReadClockFailure.observed (s : SlotCPU) : ReadClockFailure → Prop
  | .zeroClock => gpr s 0 = 0
  | .expired =>
    let now := (gpr s 0).toNat
    0 < now ∧ ((memLoad s.external deadlineAddr 64).toNat ≤ now ∨
      (memLoad s.external finishByAddr 64).toNat ≤ now)

def readClockRejected (r : KernelRun) (k n : Nat) (prior : Bytes)
    (reason : ReadClockFailure) : Prop :=
  ∃ a b guardEnd c d branch e,
    k ≤ a ∧ a < b ∧ b < guardEnd ∧ guardEnd < c ∧ c < d ∧ d < branch ∧ branch < e ∧ e < k+n ∧
    serviceArrival r a ServiceSite.readResume = true ∧ readCountOK (dword (r.state (a+1)).cpu 0) ∧
    serviceArrival r b ServiceSite.clockResult = true ∧ reason.observed (slotCpu r (b+1)) ∧
    (r.state guardEnd).cpu.RIP = pcAt ServiceSite.applyMask ∧ serviceArrival r guardEnd ServiceSite.readExit = true ∧
    (dword (r.state (guardEnd+1)).cpu 3).toInt = -1 ∧
    serviceArrival r c ServiceSite.takeResume = true ∧ (dword (r.state (c+1)).cpu 0).toInt = -1 ∧
    serviceArrival r d ServiceSite.postResume = true ∧ dword (r.state (d+1)).cpu 0 = 0 ∧
    (r.state branch).cpu.RIP = pcAt ServiceSite.postBranch ∧ serviceArrival r branch ServiceSite.postFailure = true ∧
    (r.state e).cpu.RIP = pcAt ServiceSite.postFailure ∧ serviceArrival r e ServiceSite.unavailable = true ∧
    (∀ i, a < i → i < e →
      serviceArrival r i ServiceSite.readResume = false ∧ serviceArrival r i ServiceSite.post = false) ∧
    Pipes.sent r k (a+1-k) .reply = prior ∧ Pipes.sent r k (e+1-k) .reply = prior

def readClockPassed (r : KernelRun) (k n : Nat) (prior : Bytes) : Prop :=
  ∃ a b c d e, k ≤ a ∧ a < b ∧ b < c ∧ c < d ∧ d < e ∧ e < k+n ∧
    serviceArrival r a ServiceSite.readResume = true ∧ readCountOK (dword (r.state (a+1)).cpu 0) ∧
    serviceArrival r b ServiceSite.clockResult = true ∧
    (let s := slotCpu r (b+1)
     inTime (gpr s 0) (memLoad s.external deadlineAddr 64)
       (memLoad s.external finishByAddr 64) = true) ∧
    serviceArrival r c ServiceSite.takeResume = true ∧ dword (r.state (c+1)).cpu 0 = dword (r.state (a+1)).cpu 0 ∧
    serviceArrival r d ServiceSite.postResume = true ∧ dword (r.state (d+1)).cpu 0 ≠ 0 ∧
    serviceArrival r e CodePort.replyHead.site = true ∧
    (∀ i, a < i → i < e →
      serviceArrival r i ServiceSite.readResume = false ∧ serviceArrival r i ServiceSite.post = false) ∧
    Pipes.sent r k (a+1-k) .reply = prior ∧ Pipes.sent r k (e+1-k) .reply = prior

def replyClockFailure (r : KernelRun) (k n : Nat) (r' : KernelRun) (k' m : Nat) : Prop :=
  ∃ (replies : List Bytes) (error : Bytes),
    let prior := replies.flatMap fun xs => (JobChannel.Harness.Frame.reply xs).bytes
    (∀ xs ∈ replies, (JobChannel.Harness.Frame.reply xs).ok .reply) ∧
    (∃ reason, readClockRejected r k n prior reason) ∧ readClockPassed r' k' m prior ∧
    error ≠ [] ∧ error <+: [0x12,0,0,0,0] ∧
    Pipes.sent r k n .reply = prior ++ error ∧ prior ++ [0x11] <+: Pipes.sent r' k' m .reply

namespace ServiceSite
/-- The return from direct_history in deliver. EAX is the length written,
or zero on failure. R14D is the room after adding the comma. -/
def historyResult : Nat := 0x2f06
/-- The unsigned test (added - 1) >= room in deliver. -/
def historyBranch : Nat := 0x2f10
/-- The zero-length return path of deliver. -/
def historyReject : Nat := 0x2f1f
/-- The addition of the retained length to used in deliver. -/
def historyAccept : Nat := 0x2f12
/-- Return from deliver in main. EDX holds the length of the reply. -/
def deliverResume : Nat := 0x4aff
/-- Branch on a zero reply length in main. -/
def deliverBranch : Nat := 0x4b01
end ServiceSite

/-- The HTTP request body includes the fixed provider suffix. The retained
history omits that suffix and adds a comma before the new fragment. -/
def historyCheck (r : KernelRun) (k n : Nat) (prior : Bytes) (x : TlsExchange)
    (needed : Nat) (accepted : Bool) : Prop :=
  ∃ a b c d e f, k < x.tick ∧ x.tick ≤ a ∧ a < b ∧ b < c ∧ c < d ∧ d < e ∧ e < f ∧ f < k+n ∧
    serviceArrival r a ServiceSite.postResume = true ∧ dword (r.state (a+1)).cpu 0 ≠ 0 ∧
    serviceArrival r b ServiceSite.historyResult = true ∧
    (let s := (r.state (b+1)).cpu
     let room := (dword s 14).toNat
     x.body.length + 1 + room = 4 * JobChannel.replyMax + History.providerEnd.length ∧
     (if accepted then (dword s 0).toNat = needed ∧ needed ≤ room
      else dword s 0 = 0 ∧ room < needed)) ∧
    (r.state c).cpu.RIP = pcAt ServiceSite.historyBranch ∧
    serviceArrival r c (if accepted then ServiceSite.historyAccept else ServiceSite.historyReject) = true ∧
    serviceArrival r d ServiceSite.deliverResume = true ∧
    (if accepted then dword (r.state (d+1)).cpu 2 ≠ 0 else dword (r.state (d+1)).cpu 2 = 0) ∧
    (r.state e).cpu.RIP = pcAt ServiceSite.deliverBranch ∧
    (if accepted then serviceArrival r f CodePort.replyHead.site = true
     else serviceArrival r e ServiceSite.postFailure = true ∧
       (r.state f).cpu.RIP = pcAt ServiceSite.postFailure ∧ serviceArrival r f ServiceSite.unavailable = true) ∧
    (∀ i, x.tick ≤ i → i < f → serviceArrival r i ServiceSite.post = false) ∧
    Pipes.sent r k (a+1-k) .reply = prior ∧ Pipes.sent r k (f+1-k) .reply = prior

def replyHistoryFailure (r : KernelRun) (k n : Nat) (r' : KernelRun) (k' m : Nat) : Prop :=
  ∃ (replies : List Bytes) (error : Bytes) (x y : TlsExchange) (needed : Nat),
    let prior := replies.flatMap fun xs => (JobChannel.Harness.Frame.reply xs).bytes
    (∀ xs ∈ replies, (JobChannel.Harness.Frame.reply xs).ok .reply) ∧
    (tlsAttempts r k n)[replies.length]? = some x ∧
    (tlsAttempts r' k' m)[replies.length]? = some y ∧
    x.reads.reverse.flatten = y.reads.reverse.flatten ∧ y.body.length < x.body.length ∧
    0 < needed ∧ historyCheck r k n prior x needed false ∧ historyCheck r' k' m prior y needed true ∧
    error ≠ [] ∧ error <+: [0x12,0,0,0,0] ∧
    Pipes.sent r k n .reply = prior ++ error ∧ prior ++ [0x11] <+: Pipes.sent r' k' m .reply

def RepliesAgree (r : KernelRun) (k n : Nat) (r' : KernelRun) (k' m : Nat) : Prop :=
  let left := Pipes.sent r k n .reply
  let right := Pipes.sent r' k' m .reply
  left <+: right ∨ right <+: left ∨
    replyClockFailure r k n r' k' m ∨ replyClockFailure r' k' m r k n ∨
    replyHistoryFailure r k n r' k' m ∨ replyHistoryFailure r' k' m r k n

/-- Mbed TLS code in the pinned service text segment. Application routines,
including all five transport routines, precede this interval. -/
def mbedPc (pc : Word) : Bool :=
  (pcAt ServiceSite.libraryStart).toNat ≤ pc.toNat &&
    pc.toNat < (pcAt ServiceSite.textEnd).toNat

def mbedCode (pc : Word) : Prop := mbedPc pc = true

/-- At entry to the send callback RSI and RDX still hold the original pointer and length,
even if the callback will fail its clock check, block, or send only part. -/
def observeTransport (r : KernelRun) (t : Nat) (opens : List (List Bytes)) :
    List (List Bytes) :=
  if serviceArrival r t ServiceSite.connect then [] :: opens
  else if serviceArrival r t ServiceSite.sendBlock && mbedPc (r.state t).cpu.RIP then
    let cpu := (r.state (t+1)).cpu
    let bytes := serviceBytes r (t+1) (gpr cpu 6) (gpr cpu 2).toNat
    (bytes :: opens.headD []) :: opens.drop 1
  else opens

def tlsTransportBuffers (r : KernelRun) (k n : Nat) : List (List Bytes) :=
  let opens := (List.range n).foldl (fun xs i => observeTransport r (k+i) xs) []
  opens.reverse.map List.reverse

/-- The pinned send_block callback uses xport_send, which loops through partial
queue insertions and returns the full length or an error. TCP retransmits
parts of this stream without making new callbacks. -/
def tlsTransportOut (r : KernelRun) (k n : Nat) : List Bytes :=
  (tlsTransportBuffers r k n).map List.flatten

def mbedArguments (f : SecureForeign) (s : SlotCPU) : Prop :=
  f.transport = false ∧
    (CleanupArgs f s ∨ (∃ op : SetupOp, op.fn = f ∧ op.input s) ∨
     (f = .mbedtls_ssl_read ∧ ReadArgs s) ∨
     (f = .mbedtls_ssl_write ∧ ∃ b, WriteArgs s b))

def mbedReturn (s t : SlotCPU) : Prop :=
  t.RIP = stackTop s ∧ stackPtr t = stackPtr s + 8

/-- Address of anchors, just beyond net_err and peer_mss in service data. -/
def transportDataEnd : Nat := 0x10002e010

/-- Address of cfg, the first transport object in service BSS. -/
def transportStateStart : Nat := 0x10002f280

/-- Transport-owned globals: the initialized error and maximum-segment-size variables, and
cfg through rto_deadline. -/
def transportOwned (a : Word) : Prop :=
  (dataStart ≤ a.toNat ∧ a.toNat < transportDataEnd) ∨
  (transportStateStart ≤ a.toNat ∧ a.toNat < deadlineAddr.toNat)

/-- Intentionally omits `Current_Event = .No_Event`, so masked external interrupts remain
allowed in ring three. -/
def mbedExecClear (c : X86.State X86.Machine.Ram) : Prop :=
  c.Event_Blocked.MOVSS_BLOCKING = false ∧
  c.Debug_Single_Step_Trap_Detected = false ∧
  Prelude.RFLAGS.TrapFlagClear c.RFLAGS ∧
  Prelude.RFLAGS.ResumeFlagClear c.RFLAGS ∧
  c.Repeat_String_Operation = false

/-- Mbed TLS entrypoints not listed here never invoke `send_block` or `receive_block`. -/
def mbedBioCapable (f : SecureForeign) : Prop :=
  f = .mbedtls_ssl_handshake ∨ f = .mbedtls_ssl_write ∨
  f = .mbedtls_ssl_read ∨ f = .mbedtls_ssl_close_notify

/-- `[0x1f, 0x164)`: linked memory/string helpers (`memcpy`..`strchr`).
`[0xf8e, 0x12aa)`: `time`, `mbedtls_platform_gmtime_r`, `mbedtls_psa_external_get_random`,
and `time`'s `syscall2` wrapper. Every outer caller return address in `secure_start`,
`secure_send`, `secure_read` and `secure_finish`, every transport routine, `exit`, `erase`,
`post`, `main`, `unavailable`, and all five pipe `SYSCALL` sites lie strictly outside this region. -/
def mbedInsideRegion (pc : Word) : Prop :=
  ((pcAt ServiceSite.copy).toNat ≤ pc.toNat ∧ pc.toNat < (pcAt 0x164).toNat) ∨
  ((pcAt ServiceSite.wallTime).toNat ≤ pc.toNat ∧ pc.toNat < (pcAt 0x12aa).toNat) ∨
  ((pcAt ServiceSite.rng).toNat ≤ pc.toNat ∧ pc.toNat < (pcAt ServiceSite.sendBlock).toNat) ∨
  mbedCode pc

/-- The 376 bytes of stack room above `globalEnd` (top of the launch page) are for
`send_block`/`receive_block`'s own frames. -/
def bioArguments (entry t : SlotCPU) : Prop :=
  t.RIP = pcAt ServiceSite.sendBlock ∨ t.RIP = pcAt ServiceSite.receiveBlock →
    let p := gpr t 6
    let n := (gpr t 2).toNat
    gpr t 7 = 0 ∧ SlotReadable t (stackPtr t) 8 ∧
    mbedCode (stackTop t) ∧ stackTop t ≠ pcAt SecureForeign.mbedtls_ssl_write.pc ∧
    globalEnd + 376 ≤ (stackPtr t).toNat ∧ (stackPtr t).toNat + 8 ≤ (stackPtr entry).toNat ∧
    ((arenaAddr.toNat ≤ p.toNat ∧ p.toNat + n ≤ connectedAddr.toNat) ∨
      ((stackPtr t).toNat + 8 ≤ p.toNat ∧ p.toNat + n ≤ (stackPtr entry).toNat)) ∧
    (t.RIP = pcAt ServiceSite.sendBlock → ∃ bs, ByteSource t p bs ∧ bs.length = n) ∧
    (t.RIP = pcAt ServiceSite.receiveBlock → WritableRange t p n)

def mbedResult (f : SecureForeign) (s t : SlotCPU) : Prop :=
  Kept s t ∧
  (f = .mbedtls_platform_zeroize → ZeroArena t.external) ∧
  (f = .mbedtls_ssl_get_alpn_protocol → ReturnedName t) ∧
  (f = .mbedtls_ssl_write → (dword t 0).toInt.toNat ≤ (gpr s 2).toNat) ∧
  (f = .mbedtls_ssl_read →
    (dword t 0).toInt.toNat ≤ (gpr s 2).toNat ∧
    ∃ bs, Resident t.external inBuf bs ∧ bs.length = (dword t 0).toInt.toNat)

def mbedFootprint (f : SecureForeign) (entry a b : SlotCPU) : Prop :=
  (if f = .mbedtls_ssl_read then ServiceReadDelta a b (stackPtr entry).toNat
   else ServiceDelta a b (stackPtr entry).toNat) ∧
  (∀ addr, ServiceFlag addr → memByte b.external addr = memByte a.external addr) ∧
  (∀ addr, transportOwned addr →
    X86.Machine.PhysicalMemory.read b.external addr =
      X86.Machine.PhysicalMemory.read a.external addr)

/-- System call 32 is `clock_gettime(CLOCK_REALTIME, ts)` (via `time`) and 33 is
`getrandom(buf, len, 0)` (via `mbedtls_psa_external_get_random`). Requiring this wherever `RIP`
points at `0f 05` excludes pipe (`0`/`1`), exit (`25`), network (`34`/`35`), and the
mid-instruction `0f 05` bytes at `0x1db99`. -/
def mbedSyscallAt (entry s : SlotCPU) : Prop :=
  (s.RIP = pcAt 0x12a6 ∧ gpr s 0 = 32 ∧ gpr s 7 = 0 ∧
    JobChannel.Startup.Window.Span SlotPages (gpr s 6).toNat 16 ∧
    apart (gpr s 6) 16 ∧
    globalEnd ≤ (gpr s 6).toNat ∧ (gpr s 6).toNat + 16 ≤ (stackPtr entry).toNat) ∨
  (s.RIP = pcAt 0x1259 ∧ gpr s 0 = 33 ∧ gpr s 2 = 0 ∧ (gpr s 6).toNat ≤ 4096 ∧
    JobChannel.Startup.Window.Span SlotPages (gpr s 7).toNat (gpr s 6).toNat ∧
    apart (gpr s 7) (gpr s 6).toNat ∧
    (∀ off < (gpr s 6).toNat,
      let a := bump (gpr s 7) off
      dataStart ≤ a.toNat ∧ a.toNat < (stackPtr entry).toNat ∧
      ¬ Protected a ∧ ¬ ServiceFlag a ∧ ¬ transportOwned a))

def mbedSendEntry (r : KernelRun) (t : Nat) : Bool :=
  serviceArrival r t ServiceSite.sendBlock && mbedPc (r.state t).cpu.RIP

def mbedSendData (r : KernelRun) (t : Nat) : Bytes :=
  let cpu := (r.state (t+1)).cpu
  serviceBytes r (t+1) (gpr cpu 6) (gpr cpu 2).toNat

def mbedTick (r : KernelRun) (i j : Nat) : Prop :=
  let entry := slotCpu r (i+1)
  serviceArrival r j SecureForeign.mbedtls_ssl_write.pc = false ∧
  (serviceUser r j = true →
    mbedInsideRegion (slotCpu r j).RIP ∧
    (memLoad (slotCpu r j).external (slotCpu r j).RIP 16 = 0x050f →
      mbedSyscallAt entry (slotCpu r j)) ∧
    (Transport.entered Harness.Spec.Runtime.large r.state j 0 →
      mbedExecClear (r.state j).cpu ∧ mbedSyscallAt entry (slotCpu r j)) ∧
    (serviceUser r (j+1) = true →
      ∀ a, sensitive a.toNat →
        X86.Machine.PhysicalMemory.read (slotCpu r (j+1)).external a =
          X86.Machine.PhysicalMemory.read (slotCpu r j).external a) ∧
    (serviceUser r (j+1) = false →
      ¬ Transport.entered Harness.Spec.Runtime.large r.state j 0 →
      ∀ x, (c6iMetalLayout.slotRange 0).contains x →
        X86.Machine.PhysicalMemory.read (r.state (j+1)).cpu.external x =
          X86.Machine.PhysicalMemory.read (r.state j).cpu.external x))

/-- Black-box behavioral contract for Mbed TLS and its non-BIO helpers. -/
def mbedSegment (r : KernelRun) (t i start : Nat) (f : SecureForeign) : Prop :=
  let entry := slotCpu r (i+1)
  ∃ stop, start ≤ stop ∧ stop ≤ t ∧
    (∀ j, start ≤ j → j < stop → mbedTick r i j) ∧
    ( (stop = t ∧
        (serviceUser r t = true →
          mbedInsideRegion (slotCpu r t).RIP ∧
          (memLoad (slotCpu r t).external (slotCpu r t).RIP 16 = 0x050f →
            mbedSyscallAt entry (slotCpu r t)))) ∨
      (∃ d, stop = d + 1 ∧ start ≤ d ∧ d < t ∧
        mbedBioCapable f ∧
        serviceUser r d = true ∧ mbedCode (slotCpu r d).RIP ∧
        serviceUser r (d+1) = true ∧
        ((slotCpu r (d+1)).RIP = pcAt ServiceSite.sendBlock ∨
         (slotCpu r (d+1)).RIP = pcAt ServiceSite.receiveBlock) ∧
        bioArguments entry (slotCpu r (d+1)) ∧
        mbedExecClear (r.state d).cpu ∧ mbedExecClear (r.state (d+1)).cpu ∧
        mbedFootprint f entry (slotCpu r start) (slotCpu r d) ∧
        mbedFootprint f entry (slotCpu r d) (slotCpu r (d+1))) ∨
      (∃ d, stop = d + 1 ∧ start ≤ d ∧ d < t ∧
        serviceUser r d = true ∧ serviceUser r (d+1) = true ∧
        mbedReturn entry (slotCpu r (d+1)) ∧
        mbedResult f entry (slotCpu r (d+1)) ∧
        mbedExecClear (r.state (d+1)).cpu ∧
        mbedFootprint f entry (slotCpu r start) (slotCpu r (d+1))))

/-- `0xffff9800` is `MBEDTLS_ERR_SSL_TIMEOUT`. -/
def mbedReoffer (r : KernelRun) (k t : Nat) : Prop :=
  (∀ i f a b, k ≤ i → i < k + a → a + 1 < b → k + b < t →
    serviceArrival r i f.pc = true →
    let entry := slotCpu r (i+1)
    ¬ mbedCode (r.state i).cpu.RIP → mbedArguments f entry →
    ¬ mbedInsideRegion (stackTop entry) →
    (∀ u, i < u → u ≤ k + b → serviceUser r u = true → ¬ mbedReturn entry (slotCpu r u)) →
    mbedSendEntry r (k + a) = true → mbedSendData r (k + a) ≠ [] →
    serviceUser r (k + b) = true →
    mbedReturn (slotCpu r (k + a + 1)) (slotCpu r (k + b)) →
    gpr (slotCpu r (k + b)) 0 = 0xffff9800 →
    (∀ j, k + a + 1 ≤ j → j < k + b → serviceUser r j = true → ¬ mbedCode (r.state j).cpu.RIP) →
    (∀ u, k + b ≤ u → u < t →
      (∀ v, i < v → v ≤ u → serviceUser r v = true → ¬ mbedReturn entry (slotCpu r v)) →
      mbedSendEntry r u = false) ∧
    (∀ m, k + b < m → m ≤ t → serviceUser r m = true → mbedReturn entry (slotCpu r m) →
      (∀ v, i < v → v < m → serviceUser r v = true → ¬ mbedReturn entry (slotCpu r v)) →
      (dword (slotCpu r m) 0).toInt < 0) ∧
    (∀ n, b ≤ n → k + n < t →
      (tlsTransportOut r k b).length = (tlsTransportOut r k n).length →
      mbedSendEntry r (k + n) = true →
      (∀ m, b ≤ m → m < n → mbedSendEntry r (k + m) = false) →
      mbedSendData r (k + n) = mbedSendData r (k + a))) ∧
  (∀ i a b n, k ≤ i → i < k + a → a + 1 < b → b ≤ n → k + n < t →
    serviceArrival r i SecureForeign.mbedtls_ssl_close_notify.pc = true →
    let entry := slotCpu r (i+1)
    ¬ mbedCode (r.state i).cpu.RIP → mbedArguments .mbedtls_ssl_close_notify entry →
    ¬ mbedInsideRegion (stackTop entry) →
    (∀ u, i < u → u ≤ k + n → serviceUser r u = true → ¬ mbedReturn entry (slotCpu r u)) →
    mbedSendEntry r (k + a) = true →
    serviceUser r (k + b) = true →
    mbedReturn (slotCpu r (k + a + 1)) (slotCpu r (k + b)) →
    (∀ j, k + a + 1 ≤ j → j < k + b → serviceUser r j = true → ¬ mbedCode (r.state j).cpu.RIP) →
    ((dword (slotCpu r (k + b)) 0).toInt < 0 ∨
      (dword (slotCpu r (k + b)) 0).toNat = (mbedSendData r (k + a)).length) →
    mbedSendEntry r (k + n) = false)

def TlsLibraryContractAt (r : KernelRun) (t : Nat) : Prop :=
  ∀ k, FirstUser r.state k → k ≤ t → Main.bootKey r k ≠ none →
    (∀ i start, k ≤ i → i < start → start ≤ t →
      ∀ f : SecureForeign, serviceArrival r i f.pc = true →
        let entry := slotCpu r (i+1)
        ¬ mbedCode (r.state i).cpu.RIP →
        mbedArguments f entry →
        ¬ mbedInsideRegion (stackTop entry) →
        (∀ u, i < u → u ≤ start → serviceUser r u = true → ¬ mbedReturn entry (slotCpu r u)) →
        serviceUser r start = true →
        mbedCode (slotCpu r start).RIP →
        mbedSegment r t i start f) ∧
    mbedReoffer r k t

end Harness.Spec.Headline
