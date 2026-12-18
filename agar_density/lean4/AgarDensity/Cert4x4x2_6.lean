import AgarDensity.Tables4x4x2

namespace AgarDensity

def bs44_6 : ByteArray := buildReachChunk 6

theorem reach_chunk_6 : checkReachChunk 6 bs44_6 = true := by
  native_decide

theorem score_chunk_6 : checkScoreChunk 6 bs44_6 = true := by
  native_decide

end AgarDensity
